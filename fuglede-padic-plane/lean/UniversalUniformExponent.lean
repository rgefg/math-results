import UniversalSTComplex

namespace UniversalFuglede
variable (p : ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

theorem hcN_eq : hcN p=p^7 := by
  simp [hcN,Fintype.card_prod,ZMod.card,← pow_add]

/-- A fixed exponent 34 is a generous sufficient quotient size for every prime.
No optimality of this exponent is claimed. -/
theorem uniform_marker_bound : 16*width (marksN p)+20 < p^34 := by
  have hp : 2≤p := (Fact.out:p.Prime).two_le
  have hx : 1≤p^7 := Nat.succ_le_of_lt (Nat.pow_pos (Fact.out:p.Prime).pos)
  let N := marksN p
  have hn : N=4*p^7 := by dsimp [N,marksN]; rw [hcN_eq]
  have hN : 1≤N := by omega
  have hW : width N≤4*N^3 := by
    unfold width
    nlinarith [show N^2≤N^3 by
      have h := Nat.mul_le_mul_left (N^2) hN
      simpa [pow_succ,Nat.mul_assoc] using h,
      show N≤N^3 by
        have h := Nat.mul_le_mul_left (N) hN
        have h' : N≤N^2 := by simpa [pow_two] using h
        have h'' := Nat.mul_le_mul_left (N^2) hN
        exact h'.trans (by simpa [pow_succ,Nat.mul_assoc] using h'')]
  have hpow : 8192≤p^13 := by
    have h := Nat.pow_le_pow_left hp 13
    norm_num at h
    exact h
  have h21 : 1≤p^21 := Nat.succ_le_of_lt (Nat.pow_pos (Fact.out:p.Prime).pos)
  have hbig : 16*width N+20≤4096*p^21+20 := by
    have he : N^3=64*p^21 := by rw [hn,mul_pow,← pow_mul]; norm_num
    have hmul := Nat.mul_le_mul_left 16 hW
    rw [he] at hmul
    omega
  have hstrong : 8192*p^21≤p^34 := by
    have h := Nat.mul_le_mul_right (p^21) hpow
    simpa [← pow_add] using h
  change 16*width N+20<p^34
  omega

theorem uniform_ranktwo_ST_complex :
    let L := p^34
    ∃ A B : Finset (G p L),
      A.card=L*p^3 ∧ B.card=L*p^3 ∧ A.Nonempty ∧
      CharSpectrumG p L (complexCharacter (p^4*L)) A B ∧
      ∀ C : Finset (G p L), ¬ STTilePairG p L A C := by
  dsimp
  haveI : NeZero (p^34) := ⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
  obtain ⟨T,hT⟩ := exists_STLayers p (p^34) (uniform_marker_bound p)
  refine ⟨layerSet p (p^34) T,freqSet p (p^34) (base p),STLayer_card p _ T hT,?_,?_,?_,?_⟩
  · rw [freqSet_card,base_card]
  · apply Finset.card_pos.mp
    rw [STLayer_card p _ T hT]
    exact Nat.mul_pos (Nat.pow_pos (Fact.out:p.Prime).pos) (Nat.pow_pos (Fact.out:p.Prime).pos)
  · exact STLayer_spectral p _ _ T hT
  · intro C
    exact STLayer_nontile p _ T hT (uniform_marker_bound p) C

#print axioms uniform_ranktwo_ST_complex
end UniversalFuglede
