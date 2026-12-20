import Presentation.SlotPublic

/-! A pointwise shared-randomness guarantee gives a deterministic
code for each prescribed finite source law. The converse therefore
continues to hold under public randomization. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}
variable {M : ℕ} {p : ℝ} {F : Fin P → RealCode r k M L}

lemma Public.select [Fintype X] (c : Public ε δ p F) (z : 0 < P)
    (x : X → Vector r) (v : ∀ a, Cube (x a)) (w : X → ℝ) (u : ∀ a, 0 ≤ w a) :
    ∃ i, ∑ a ∈ univ.filter (fun a => ¬(F i).Good ε δ (x a)), w a ≤ p * ∑ a, w a := by
  let f (i : Fin P) := ∑ a ∈ univ.filter (fun a => ¬(F i).Good ε δ (x a)), w a
  have b : ∑ i, f i ≤ ∑ _i : Fin P, p * ∑ a, w a := by
    calc
      _ = ∑ a, ((univ.filter (fun i => ¬(F i).Good ε δ (x a))).card:ℝ) * w a := by
        simp only [f,sum_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        rw [← sum_filter,sum_const,nsmul_eq_mul]
      _ ≤ ∑ a, p*P*w a := sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (c _ (v _)) (u _)
      _ = _ := by rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  obtain ⟨i,_,e⟩ := exists_le_of_sum_le
    (show (univ : Finset (Fin P)).Nonempty from ⟨⟨0,z⟩,mem_univ _⟩) b
  exact ⟨i,e⟩

lemma Public.grid (c : Public ε δ p F) (z : 0 < P) (n : ℕ) :
    ∃ i, (F i).Reliable n ε δ p := by
  obtain ⟨i,v⟩ := c.select z (sample (n:=n)) sample_cube (fun _ => 1) (fun _ => zero_le_one)
  let W := univ.filter (fun x : Point n r => ¬(F i).Good ε δ (sample x))
  refine ⟨i,W,?_,fun x h => of_not_not fun d => h (mem_filter.mpr ⟨mem_univ _,d⟩)⟩
  rw [fraction,div_le_iff₀ (by positivity)]
  simpa only [W,sum_const,nsmul_eq_mul,mul_one,card_univ,point_count,Nat.cast_pow] using v

theorem Public.limits (c : Public ε δ p F) (z : 0 < P) (h : RangeOK L ε δ) (b : p ≤ 1/2) :
    1 ≤ p + (3*ε)^r * (M * (3/δ)^k) ∧
    1 ≤ p + (3*ε)^r * (M * (3*L/δ)^r) ∧
    (k ≤ r → δ ≤ ε → Regimes (5*ε) (M * (5*ε)^(r-k)) p (quota r k)
      (extent k δ) (L * extent k δ) k) := by
  obtain ⟨i,t⟩ := c.grid z (meshN k L ε δ)
  exact (F i).limits h b t

end
end Presentation.Mesh
