import Proof.CubeDet

/-! The finite subset construction gives a whole interval at the cost
of a logarithmic number of additional binary coordinates. -/
namespace BD.Cube
open Finset Matrix Presentation.DetRange Real
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {k n bits : ℕ}

lemma extend_cofactor {U : Matrix X X ℤ} (s j : X) (h : Binary U) (u : U.det = 1)
    (room : Fintype.card X+5+4*bits ≤ n) (bank : 1+Fintype.card X ≤ 2^bits) :
    (cof U s j).natAbs ≤ bStar n := by
  by_cases z : cof U s j = 0
  · simp [z]
  apply lower_bStar
  intro i hi
  have large : (i:ℤ) ≤ 1 * |(U.updateRow s (pick j)).det| := by
    rw [one_mul,←Int.natCast_natAbs]
    exact_mod_cast hi
  have r := scaled_primitive_interval (s:=s) (j:=j) (A:=U) (D:=i) (B:=1) (W:=1)
    (R:=∅) (C:=∅) (k:=bits) le_rfl ⟨U s,by rw [updateRow_eq_self,u]⟩
    (fun x _ y => by simpa using digit_bound (h x y) 0) (by decide)
    (fun x y _ _ _ => h x y) (by rw [mul_one]; exact_mod_cast bank) z large
  apply r.pad
  rw [card_empty]
  omega

variable {D : Sets k → ℝ} {b : X}

def Layers (b : X) (D : Sets k → ℝ) :=
  D ∅ = 1 ∧ ∀ S : Sets k, S.Nonempty →
    ∃ B : Matrix X X ℤ, Core.Good B b (capacity S) (D S)

lemma Layers.list (h : Layers b D) (E : Listing k) :
    ∃ G : Masks k → Matrix X X ℤ, G 0 = 1 ∧
      (∀ i, i ≠ 0 → ∀ a c, |G i a c| ≤ capacity (E.e i)) ∧
      (∀ i, i ≠ 0 → G i b b = 0) ∧ (∀ i, (G i).det = 1) ∧
      ∀ i, D (E.e i) ≤ |(cof (G i) b b:ℝ)| := by
  have aux (i : Masks k) : ∃ A : Matrix X X ℤ, (i = 0 → A = 1) ∧
      (i ≠ 0 → Core.Good A b (capacity (E.e i)) (D (E.e i))) := by
    by_cases ne : i = 0
    · exact ⟨1,fun _ => rfl,fun x => (x ne).elim⟩
    obtain ⟨A,t⟩ := h.2 _ (E.nonempty ne)
    exact ⟨A,fun x => (ne x).elim,fun _ => t⟩
  choose G init g using aux
  refine ⟨G,init 0 rfl,fun i ne => (g i ne).bound,fun i ne => (g i ne).hole,?_,?_⟩
  · intro i
    by_cases e : i = 0
    · rw [init i e,det_one]
    exact (g i e).det
  intro i
  by_cases e : i = 0
  · have eq : pick b = (1:Matrix X X ℤ) b := by
      ext a
      simp [pick,Pi.single_apply,Matrix.one_apply,eq_comm]
    rw [init i e,e,E.first,h.1,cof,eq,updateRow_eq_self,det_one,Int.cast_one,abs_one]
  exact (g i e).gain

theorem product_interval (h : Layers b D) (pos : ∀ S, 0 ≤ D S)
    (room : 2^k * Fintype.card X + 5 + 4*bits ≤ n)
    (bank : 1 + 2^k * Fintype.card X ≤ 2^bits) :
    ∏ S, D S ≤ (2:ℝ)^(2^k-1) * bStar n := by
  obtain ⟨E⟩ := listing_exists k
  obtain ⟨G,base,bound,clear,one,gain⟩ := h.list E
  obtain ⟨U,bit,det,size⟩ := large_cofactor E b G base bound clear one
  have card : Fintype.card (Masks k × X) = 2^k * Fintype.card X := by
    rw [Fintype.card_prod,Fintype.card_fin]
  have ok := extend_cofactor (0,b) (prev (2^k) 0,b) bit det
    (show Fintype.card (Masks k × X)+5+4*bits ≤ n by rwa [card])
    (by rwa [card])
  rw [←Fintype.prod_equiv E.e (D ∘ E.e) D (fun _ => rfl)]
  refine (prod_le_prod (fun i _ => pos (E.e i)) (fun i _ => gain i)).trans ?_
  have step : ∏ i, |cof (G i) b b| ≤ (2:ℤ)^(2^k-1) * (bStar n:ℤ) := by
    apply size.trans
    rw [← Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ok) (by positivity)
  exact_mod_cast step

theorem log_interval (h : Layers b D) (pos : ∀ S, 0 < D S)
    (room : 2^k * Fintype.card X + 5 + 4*bits ≤ n)
    (bank : 1 + 2^k * Fintype.card X ≤ 2^bits) :
    ∑ S, log (D S) ≤ (2:ℝ)^k * log 2 + log (bStar n:ℝ) := by
  have pp := prod_pos (s:=univ) (fun S _ => pos S)
  have f := product_interval h (fun S => (pos S).le) room bank
  have p := log_le_log pp f
  have q : 0 < (bStar n:ℝ) := by
    have := one_le_bStar (n:=n) (by omega)
    exact_mod_cast (show 0 < bStar n by omega)
  rw [log_prod _ _ (fun S _ => (pos S).ne'),log_mul (by positivity) q.ne',log_pow] at p
  apply p.trans
  apply add_le_add_right _ _
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
  exact_mod_cast Nat.sub_le (2^k) 1

end
end BD.Cube
