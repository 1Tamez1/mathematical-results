import Proof.Explicit
import Proof.Gap
import Proof.Distance

/-! Three genuine least orders. The witnesses and their minimality
are part of the interface. -/
namespace BD
open Real Matrix Presentation.DetRange Filter
open scoped Classical
noncomputable section

variable {n d : ℕ}

lemma explicit_covers_linear (hn : 1024 ≤ n) : n ≤ ⌊explicitSize n⌋₊ := by
  apply explicit_iff.mpr
  have t : 2^(8*n) ≤ n^(n-2) := calc
    _ ≤ 2^(10*(n-2)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^10)^(n-2) := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left (by simpa using hn : 2^10 ≤ n) _
  apply (Nat.mul_le_mul_left (n^2) t).trans
  rw [←pow_add,Nat.add_sub_of_le (by omega : 2 ≤ n)]

theorem any_entry (d : ℕ) : ∃ n : ℕ, Entry n d := by
  refine ⟨1024+d,explicit_entry (by omega) ?_⟩
  exact (by omega : d ≤ 1024+d).trans (explicit_covers_linear (by omega))

theorem any_det (d : ℕ) : ∃ n : ℕ, DetValue n d := by
  obtain ⟨n,h⟩ := any_entry d
  exact ⟨n,realized_det (realized_iff.mpr h)⟩

theorem any_max (d : ℕ) : ∃ n : ℕ, d ≤ M n := by
  obtain ⟨n,h⟩ := any_det d
  exact ⟨n,h.le⟩

def leastMax (d : ℕ) := Nat.find (any_max d)
def leastDet (d : ℕ) := Nat.find (any_det d)
def leastEntry (d : ℕ) := Nat.find (any_entry d)

theorem least_orders (d : ℕ) :
    (d ≤ M (leastMax d) ∧ ∀ n, d ≤ M n → leastMax d ≤ n) ∧
    (DetValue (leastDet d) d ∧ ∀ n, DetValue n d → leastDet d ≤ n) ∧
    (Entry (leastEntry d) d ∧ ∀ n, Entry n d → leastEntry d ≤ n) :=
  ⟨⟨Nat.find_spec (any_max d),fun _ => Nat.find_min' (any_max d)⟩,
    ⟨Nat.find_spec (any_det d),fun _ => Nat.find_min' (any_det d)⟩,
    ⟨Nat.find_spec (any_entry d),fun _ => Nat.find_min' (any_entry d)⟩⟩

theorem least_comparison (hd : 2 ≤ d) :
    2 ≤ leastMax d ∧ leastMax d ≤ leastDet d ∧ leastDet d ≤ leastEntry d ∧
    leastEntry d ≤ leastMax d + added transferConstant (leastMax d) := by
  obtain ⟨⟨a,p⟩,⟨b,t⟩,⟨c,r⟩⟩ := least_orders d
  have g : 2 ≤ leastMax d := by
    by_contra! h
    have := M_tiny h
    omega
  exact ⟨g,p _ b.le,t _ (realized_det (realized_iff.mpr c)),
    r _ (realized_iff.mp (all_orders g a))⟩

/-- This predicate suffices for asymptotic inversion of the size bounds. -/
def MinimalWindow (f : ℕ → ℕ) :=
  ∀ d : ℕ, d ≤ M (f d) ∧ ∀ m : ℕ, 2 ≤ m → m < f d → bStar m < d

theorem least_windows : MinimalWindow leastMax ∧ MinimalWindow leastDet ∧
    MinimalWindow leastEntry := by
  refine ⟨?_,?_,?_⟩
  · intro d
    obtain ⟨g,p⟩ := (least_orders d).1
    refine ⟨g,fun m _ h => lt_of_not_ge ?_⟩
    exact fun hd => h.not_ge (p m (hd.trans (bStar_le_M _)))
  · intro d
    obtain ⟨g,p⟩ := (least_orders d).2.1
    refine ⟨g.le,fun m hm h => lt_of_not_ge ?_⟩
    exact fun hd => h.not_ge (p m (realized_det (star_spec hm hd)))
  intro d
  obtain ⟨g,p⟩ := (least_orders d).2.2
  refine ⟨(realized_det (realized_iff.mpr g)).le,fun m hm h => lt_of_not_ge ?_⟩
  exact fun hd => h.not_ge (p m (realized_iff.mp (star_spec hm hd)))

theorem MinimalWindow.grows {f : ℕ → ℕ} (a : MinimalWindow f) : Tendsto f atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (M m+1)] with d h
  by_contra! bad
  exact h.not_gt (Nat.lt_succ.mpr ((a d).1.trans (M_mono bad.le)))

end
end BD

