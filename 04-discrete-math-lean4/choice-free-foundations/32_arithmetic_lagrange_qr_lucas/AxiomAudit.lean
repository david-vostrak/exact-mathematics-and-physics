/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  AxiomAudit.lean
  Exhaustive kernel axiom audit for every major theorem across Core and all
  five constructive arithmetic combinatorics pillars (CRT, Wilson, Lucas,
  Quadratic Reciprocity, and Lagrange Four Squares).
-/
import ArithmeticCombinatorics

-- Core foundations
#print axioms ArithmeticCombinatorics.extGcd_spec
#print axioms ArithmeticCombinatorics.prime_dvd_mul
#print axioms ArithmeticCombinatorics.nodup_same_length_prod
#print axioms ArithmeticCombinatorics.nodup_same_length_sum
#print axioms ArithmeticCombinatorics.pigeonhole_common

-- Pillar 1: Chinese Remainder Theorem
#print axioms ArithmeticCombinatorics.crt_two_coprime
#print axioms ArithmeticCombinatorics.crt_two_unique
#print axioms ArithmeticCombinatorics.crt_list_coprime
#print axioms ArithmeticCombinatorics.crt_list_unique

-- Pillar 2: Wilson, Fermat, and Euler's Criterion
#print axioms ArithmeticCombinatorics.involution_pairing_prod
#print axioms ArithmeticCombinatorics.wilson_theorem_all_primes
#print axioms ArithmeticCombinatorics.wilson_converse
#print axioms ArithmeticCombinatorics.fermat_two_square_lemma
#print axioms ArithmeticCombinatorics.fermat_two_square_exists
#print axioms ArithmeticCombinatorics.fermat_little_theorem
#print axioms ArithmeticCombinatorics.euler_criterion_res
#print axioms ArithmeticCombinatorics.euler_criterion_nonres
#print axioms ArithmeticCombinatorics.euler_criterion_iff

-- Pillar 3: Lucas's Binomial Theorem
#print axioms ArithmeticCombinatorics.vandermonde_binom
#print axioms ArithmeticCombinatorics.prime_dvd_binom
#print axioms ArithmeticCombinatorics.binom_mul_p_mod
#print axioms ArithmeticCombinatorics.lucas_theorem_all_p_nk
#print axioms ArithmeticCombinatorics.lucas_theorem_base_p_digits
#print axioms ArithmeticCombinatorics.prime_dvd_binom_of_mod_gt

-- Pillar 4: Universal Law of Quadratic Reciprocity
#print axioms ArithmeticCombinatorics.gauss_lemma
#print axioms ArithmeticCombinatorics.eisenstein_parity_lemma
#print axioms ArithmeticCombinatorics.eisenstein_row_count
#print axioms ArithmeticCombinatorics.eisenstein_lattice_sum
#print axioms ArithmeticCombinatorics.quadratic_reciprocity_eisenstein
#print axioms ArithmeticCombinatorics.first_supplement_qr
#print axioms ArithmeticCombinatorics.second_supplement_qr

-- Pillar 5: Lagrange's Four-Square Theorem
#print axioms ArithmeticCombinatorics.euler_four_square_identity
#print axioms ArithmeticCombinatorics.euler_four_square_identity_conj
#print axioms ArithmeticCombinatorics.euler_four_square_identity_nat
#print axioms ArithmeticCombinatorics.pigeonhole_sum_two_squares_plus_one
#print axioms ArithmeticCombinatorics.four_square_descent_prime
#print axioms ArithmeticCombinatorics.primeFourSquaresWitness_spec
#print axioms ArithmeticCombinatorics.lagrangeWitness_spec
#print axioms ArithmeticCombinatorics.lagrange_four_squares_all_n
