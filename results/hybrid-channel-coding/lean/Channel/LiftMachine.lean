import Channel.LiftCast

/-! The folded device has a single seed and no flagged point. Pack
all bits and all source residues into an integer via mixed radix. -/
namespace Channel.Unroll
open Presentation.Mesh Finset Arithmetic Fold

variable {r h n b j Q u M : ℕ} {a L δ ε p : ℝ} {x : Vec r} {y : Vec (r+h)}

def size (r h u : ℕ) := 2^(r+h) * (u+2)^r

def packing (r h u : ℕ) :
    (Fin (r+h) → Fin 2) × (Fin r → Fin (u+2)) ≃ Fin (size r h u) :=
  pair (block (r+h) (Equiv.refl _)) (block r (Equiv.refl _))

section

variable {α : Type} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]

def restoreTag (n r h b Q u : ℕ) (a δ : α) (m : Fin (size r h u)) (z : Fin (r+h) → ℤ)
    (i : Fin r) : α :=
  let v := (packing r h u).symm m
  (readBins n r h b Q u a δ v.1 v.2 z i:α) / n

def device (n r h b Q u : ℕ) (a δ : α) : Machine r (r+h) (size r h u) 1 α where
  wire _ := waves h b Q a
  tag _ x := packing r h u (branches h b Q a x, residues u (fun i => ⌊n*x i⌋₊))
  read m y := restoreTag n r h b Q u a δ m (fun i => ⌊y i/δ⌋)
  flag _ _ := false

end

theorem refines (n r h b Q u : ℕ) (l d : ℚ) :
    Refines (device n r h b Q u l d) (device n r h b Q u (l:ℝ) (d:ℝ)) := by
  constructor
  · intro _ x
    exact waves_over _ _ _ _ _
  · intro _ x
    have e (i : Fin r) : ⌊(n:ℝ)*over x i⌋₊ = ⌊(n:ℚ)*x i⌋₊ := cell_over n (x i)
    simp only [device,branches_over,e]
  · intro m y
    have f (i : Fin (r+h)) : ⌊over y i/(d:ℝ)⌋ = ⌊y i/d⌋ := congrFun (observe_over d y) i
    funext i
    simp only [device,restoreTag,read_over,f]
    rw [over,restoreTag,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  intro t x
  rfl

lemma tag_borel (n r h b Q u : ℕ) (a δ : ℝ) (t : Fin 1) :
    Measurable ((device n r h b Q u a δ).tag t) := by
  refine from_signature ((Fold.bits_borel r h b Q a).prodMk (coarse_borel n)) ?_
  intro x y he
  have t : branches h b Q a x = branches h b Q a y := congrArg Prod.fst he
  have v : (fun i => ⌊(n:ℝ)*x i⌋₊) = fun i => ⌊(n:ℝ)*y i⌋₊ := congrArg Prod.snd he
  simp only [device,t,v]

lemma read_borel (n r h b Q u : ℕ) (a δ : ℝ) :
    Measurable (Function.uncurry (device n r h b Q u a δ).read) :=
  table_borel δ (restoreTag n r h b Q u a δ)

end Channel.Unroll
