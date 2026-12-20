import Presentation.SlotLookup

/-! Construct a single regular analog encoder per bank. Each input
has a deterministic simultaneous guarantee against every observation error
outside a small set of banks. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

variable (b : Budget n k B S σ L)

def Budget.code (s m : ℕ) (δ : ℝ) (h : Bank S (k+m)) :
    RealCode (k+m) k (alphabet n B s k m) L where
  analog := transmit n B σ L h
  digital := message n B s k m h
  decode := fun p z => lookup n B s k m σ L δ h p (reading δ z)
  bounded := fun _ => b.signal_range _
  lip := fun _ _ z v => b.signal_lip z v

lemma Budget.success {h : Bank S (k+m)} {x : Vector (k+m)}
    (d : 0 < δ) (q : 3*δ < σ) (a : 1 ≤ n*ε)
    (v : Cube x) (t : s ≤ (erased n k h x)ᶜ.card) :
    (b.code s m δ h).Good ε δ x := by
  intro z u
  let p := message n B s k m h x
  let y := lookup n B s k m σ L δ h p (reading δ z)
  have f : Possible n B s k m σ L δ h p (reading δ z) x :=
    ⟨v,rfl,z,u,rfl⟩
  have g : Possible n B s k m σ L δ h p (reading δ z) y := lookup_spec f
  obtain ⟨w,e,z',v',t'⟩ := g
  have r := match_of_message v w (show message n B s k m h x = message n B s k m h y from e.symm)
  have i : Within δ (transmit n B σ L h x) z := u
  have c := b.recover v w r (reading_matches d q i v' t'.symm) t
  exact close_of_coarse v w c a b.levels

def failures (F : Bank S (k+m) → RealCode (k+m) k P L)
    (ε δ : ℝ) (x : Vector (k+m)) :=
  univ.filter (fun h => ¬(F h).Good ε δ x)

theorem Budget.pointwise (m : ℕ) (jp : j ≤ k) (d : 0 < δ) (q : 3*δ < σ)
    (a : 1 ≤ n*ε) (x : Vector (k+m)) (v : Cube x) :
    (failures (b.code (k-j+1) m δ) ε δ x).card ≤
      (k+m).choose j * S^(k+m-j) := by
  refine le_trans (card_le_card ?_) (shift_bound n k j S x)
  intro h e
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  by_contra! p
  exact (mem_filter.mp e).2 (b.success d q a v ((survivors p).resolve_right (not_lt.mpr jp)))

end
end Presentation.Mesh
