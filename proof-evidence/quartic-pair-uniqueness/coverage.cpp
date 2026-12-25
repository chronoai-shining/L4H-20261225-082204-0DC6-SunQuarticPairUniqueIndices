#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using Byte = std::uint8_t;
using Word = std::uint64_t;
using Integer = std::uint64_t;

Integer fourth(Integer n) { return n * n * n * n; }

void increment(std::vector<Byte>& table, std::size_t index) {
    if (table[index] < 2) ++table[index];
}

struct Scores {
    std::vector<Byte> left, right;
};

Scores scores(std::size_t limit) {
    Scores result{std::vector<Byte>(limit+1), std::vector<Byte>(limit+1)};
    for (Integer a = 0; fourth(a) <= limit; ++a)
        for (Integer b = 0; fourth(a) + b*b <= limit; ++b)
            increment(result.left, fourth(a) + b*b);
    for (Integer c = 0; fourth(c) <= 25*limit; ++c)
        for (Integer d = 0; fourth(c) + d*d <= 25*limit; ++d) {
            auto score = fourth(c) + d*d;
            if (score % 25 == 0) increment(result.right, score / 25);
        }
    return result;
}

Byte direct_saturated(const Scores& s, std::size_t n) {
    unsigned count = 0;
    for (std::size_t a = 0; a <= n; ++a) {
        count += s.left[a] * s.right[n-a];
        if (count >= 2) return 2;
    }
    return count;
}

Word shifted(const std::vector<Word>& mask, std::size_t block, unsigned amount) {
    if (amount == 0) return mask[block];
    Word result = mask[block] << amount;
    if (block > 0) result |= mask[block-1] >> (64-amount);
    return result;
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::invalid_argument("usage: coverage LIMIT");
    const std::size_t limit = std::stoull(argv[1]);
    if (limit < 10000 || limit > 200000000) throw std::invalid_argument("unsupported limit");
    const Scores s = scores(limit);
    const std::vector<std::size_t> exceptions{0,7,8,23,44,47};
    auto num_blocks = (limit+64) / 64;
    std::vector<Word> right_once(num_blocks), right_twice(num_blocks);
    std::vector<Word> seen_once(num_blocks), seen_twice(num_blocks);
    for (std::size_t i = 0; i <= limit; ++i) {
        Word bit = Word{1} << (i % 64);
        if (s.right[i] > 0) right_once[i/64] |= bit;
        if (s.right[i] > 1) right_twice[i/64] |= bit;
    }

    // Multiples of 16 reduce to smaller inputs by the proved scaling bijection.
    // The six known primitive exceptions are checked independently below.
    constexpr Word multiples = 0x0001000100010001ULL;
    std::fill(seen_twice.begin(), seen_twice.end(), multiples);
    for (auto n : exceptions) seen_twice[n/64] |= Word{1} << (n % 64);
    if (unsigned tail = (limit+1) % 64; tail != 0)
        seen_twice.back() |= ~Word{0} << tail;

    std::vector<std::size_t> live(num_blocks);
    for (std::size_t i = 0; i < live.size(); ++i) live[i] = i;
    std::size_t shifts = 0;
    std::size_t block_visits = 0;
    for (std::size_t a = 0; a <= limit && !live.empty(); ++a) {
        if (s.left[a] == 0) continue;
        ++shifts;
        std::size_t first = a/64;
        unsigned offset = a % 64;
        std::size_t remaining = 0;
        for (std::size_t block : live) {
            if (block < first) {
                live[remaining++] = block;
                continue;
            }
            ++block_visits;
            std::size_t j = block - first;
            Word once = shifted(right_once, j, offset);
            Word twice = s.left[a] == 2 ? once : shifted(right_twice, j, offset);
            seen_twice[block] |= twice | (seen_once[block] & once);
            seen_once[block] |= once;
            if (seen_twice[block] != ~Word{0}) live[remaining++] = block;
        }
        live.resize(remaining);
    }

    for (auto n : exceptions)
        if (direct_saturated(s, n) != 1) throw std::runtime_error("exception has wrong count");
    for (std::size_t n = 0; n <= 10000; ++n) {
        auto reduced = n;
        while (reduced > 0 && reduced % 16 == 0) reduced /= 16;
        bool exceptional = std::binary_search(exceptions.begin(), exceptions.end(), reduced);
        if (direct_saturated(s, n) != (exceptional ? 1 : 2))
            throw std::runtime_error("independent small input mismatch");
    }
    std::cout << "limit " << limit << ", shifts " << shifts << ", block updates "
              << block_visits << ", unresolved blocks " << live.size() << '\n';
    for (auto block : live)
        for (Word missing = ~seen_twice[block]; missing; missing &= missing-1) {
            std::size_t n = 64*block + std::countr_zero(missing);
            std::cout << "unresolved " << n << " direct count " << unsigned(direct_saturated(s,n)) << '\n';
        }
    if (!live.empty()) return 1;
    std::cout << "Every primitive nonexception has at least two representations. "
              << "The six primitive exceptions have exactly one.\n";
}
