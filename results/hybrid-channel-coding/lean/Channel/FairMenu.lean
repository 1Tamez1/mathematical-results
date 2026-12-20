import Channel.ReaderOrders

/-! A sharper seed count for the selected program. The constants for
the digital alphabet play no role in the seed length. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {r k m P M j : ℕ} {L ε δ p : ℝ}

def seedCap (r k : ℕ) := (range (k+1)).sup (Nat.choose r)

lemma cap_choose (r : ℕ) (u : j ≤ k) : r.choose j ≤ seedCap r k :=
  le_sup (f:=Nat.choose r) (mem_range.mpr (Nat.lt_succ.mpr u))

lemma cap_pos (r k : ℕ) : 0 < seedCap r k := by
  exact (Nat.choose_pos (Nat.zero_le r)).trans_le (cap_choose r (Nat.zero_le k))

lemma cap_middle (r k : ℕ) : seedCap r k ≤ r.choose (r/2) :=
  Finset.sup_le (fun i _ => Nat.choose_le_middle i r)

lemma cap_pow (r k : ℕ) : seedCap r k ≤ 2^r :=
  (cap_middle r k).trans (Nat.choose_le_two_pow _ _)

def SeedMenu (r k : ℕ) (p : ℝ) (P : ℕ) :=
  P = 1 ∨ ∃ j, j ≤ k ∧ j ≤ r ∧ P = seedCount r j p

open Arithmetic in
lemma menu_plan (n k m : ℕ) (L δ p : ℝ) :
    SeedMenu (k+m) k p (seeds (planReal n k m L δ p)) := by
  unfold planReal
  rcases select_cases n k m (cycles n δ) (bidReal n k m L δ p) k with f|⟨j,_,c,f⟩
  · rw [f]; exact Or.inl rfl
  rw [f]
  simp only [bidReal]
  split
  · exact Or.inr ⟨j,c,c.trans (Nat.le_add_right k m),rfl⟩
  exact Or.inl rfl

def MenuOffer (r k : ℕ) (L ε δ p : ℝ) :=
  ∃ M P, 0 < P ∧ SeedMenu r k p P ∧ PrivateWith (coins P) r k L ε δ p M ∧
    (M:ℝ) ≤ readerCost r k * riskPrice r k (1/ε) L δ p

lemma menu_all (r k : ℕ) (h : Admissible L ε δ p)
    (w : riskPrice r k (1/ε) L δ p = allPrice r k (1/ε) L δ) :
    MenuOffer r k L ε δ p := by
  obtain ⟨M,g,b⟩ := (all_scales r k h).2
  have l := zero_le_one.trans h.slope
  have t := (everywhere_iff l h.acc.le h.noise).mpr g
  refine ⟨M,1,Nat.one_pos,Or.inl rfl,t.privateWith l h.risk _,?_⟩
  rw [w]
  exact b.trans (mul_le_mul_of_nonneg_right (reader_factor _ _)
    (zero_le_one.trans (Fold.all_one _ _ _ _ _)))

lemma menu_zero (r : ℕ) (b : 0 < k) (h : Admissible L ε 0 p) (e : 0 < p) :
    MenuOffer r k L ε 0 p := by
  have l := zero_le_one.trans h.slope
  have w : (1:ℝ) ≤ readerCost r k * riskPrice r k (1/ε) L 0 p := by
    simpa [riskPrice,b.ne',e.ne'] using reader_one r k
  rcases Nat.eq_zero_or_pos r with z|z
  · subst r
    have a := (everywhere_iff l h.acc.le h.noise).mpr (no_input k ε 0 h.slope)
    exact ⟨1,1,Nat.one_pos,Or.inl rfl,a.privateWith l h.risk _,by simpa using w⟩
  haveI : Nonempty (Fin r) := ⟨⟨0,z⟩⟩
  have t : 0 < seedCount r 1 p := seed_positive e z
  have low : (r:ℝ) ≤ p*seedCount r 1 p := by simpa only [Nat.choose_one_right] using seed_lower e r 1
  obtain ⟨n,y,_⟩ := levels_bounds h.acc h.coarse
  haveI := coins_prob t
  refine ⟨1,_,t,Or.inr ⟨1,b,z,rfl⟩,?_,by simpa using w⟩
  simpa only [Nat.add_sub_of_le b] using
    (blind_finite n h.slope y h.acc.le t low).pad (k-1) l h.acc.le h.noise

theorem private_menu (r k : ℕ) (h : Admissible L ε δ p) (e : 0 < p) :
    MenuOffer r k L ε δ p := by
  rcases Nat.eq_zero_or_pos k with z|z
  · subst k
    apply menu_all _ _ h
    rw [riskPrice,if_pos rfl]
    exact (no_output_price r ((one_le_div h.acc).mpr h.coarse) h.slope h.noise h.bounded).symm
  rcases h.noise.eq_or_lt with d|d
  · subst δ
    exact menu_zero r z h e
  rcases lt_or_ge k r with g|g
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le g.le
    have w : Arithmetic.overheadFactor k m ≤ readerCost (k+m) k := by
      rw [readerCost,add_tsub_cancel_left]
      exact (le_max_left _ _).trans (le_max_right _ _)
    have v := Arithmetic.real_algorithm k m ⟨h.slope,h.acc,d,h.bounded⟩ h.coarse h.risk h.half
    refine ⟨_,_,v.valid.pos,menu_plan _ _ _ _ _ _,
      v.valid.privateWith (zero_le_one.trans h.slope) h.acc.le h.noise,?_⟩
    rw [riskPrice,if_neg z.ne',if_neg d.ne',if_pos g,add_tsub_cancel_left]
    exact v.upper.trans (mul_le_mul_of_nonneg_right w
      (zero_le_one.trans (price_one _ _ _ _ _ _)))
  exact menu_all _ _ h (by rw [riskPrice,if_neg z.ne',if_neg d.ne',if_neg (not_lt.mpr g)])

end
end Channel.Domain
