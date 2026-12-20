import Presentation.SlotRecover

/-! A countable decoding table, even though the input and the noisy
observations are continuous. No assumptions on error distributions. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

def reading (δ : ℝ) (z : Vector k) : Fin k → ℤ := fun i => ⌊z i / δ⌋

lemma reading_range (u : 0 < δ) (z : Vector k) (i : Fin k) :
    (reading δ z i:ℝ) * δ ≤ z i ∧ z i < (reading δ z i:ℝ)*δ+δ := by
  refine ⟨(le_div_iff₀ u).mp (Int.floor_le _),?_⟩
  have t := (div_lt_iff₀ u).mp (Int.lt_floor_add_one (z i / δ))
  rwa [add_mul,one_mul] at t

lemma reading_matches {x y z z' : Vector k} (d : 0 < δ) (q : 3*δ < σ)
    (u : Within δ x z) (v : Within δ y z') (t : reading δ z = reading δ z') :
    Similar σ x y := by
  intro i
  have f := reading_range d z i
  rw [t] at f
  obtain ⟨a,b⟩ := reading_range d z' i
  constructor <;> linarith [f.1,f.2,(u i).1,(u i).2,(v i).1,(v i).2]

lemma bin_close {x y : ℝ} (v : 0 ≤ y) (q : bin n x = bin n y)
    (a : 1 ≤ n*ε) (p : 0 < n) : x ≤ y+ε := by
  have t := bin_start n v
  rw [← q] at t
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  linarith [bin_end n x]

lemma close_of_coarse {x y : Vector r} (v : Cube x) (w : Cube y)
    (q : coarse n x = coarse n y) (a : 1 ≤ n*ε) (p : 0 < n) : Within ε x y :=
  fun i => ⟨bin_close (w i).1 (congrFun q i) a p,bin_close (v i).1 (congrFun q.symm i) a p⟩

def Possible (n B s k m : ℕ) (σ L δ : ℝ) (h : Bank S (k+m))
    (p : Fin (alphabet n B s k m)) (z : Fin k → ℤ) (x : Vector (k+m)) :=
  Cube x ∧ message n B s k m h x = p ∧
    ∃ y, Within δ (transmit n B σ L h x) y ∧ reading δ y = z

def lookup (n B s k m : ℕ) (σ L δ : ℝ) (h : Bank S (k+m))
    (p : Fin (alphabet n B s k m)) (z : Fin k → ℤ) : Vector (k+m) :=
  if v : ∃ x, Possible n B s k m σ L δ h p z x then Classical.choose v else 0

lemma lookup_spec {x : Vector (k+m)} {h : Bank S (k+m)}
    {p : Fin (alphabet n B s k m)} {z : Fin k → ℤ}
    (e : Possible n B s k m σ L δ h p z x) :
    Possible n B s k m σ L δ h p z (lookup n B s k m σ L δ h p z) := by
  have v := Exists.intro _ e
  rw [lookup,dif_pos v]
  exact Classical.choose_spec v

end
end Presentation.Mesh
