import Channel.FairModulo

/-! A computable reindexing of an arbitrary program. Every reading is
decoded with the original table. -/
namespace Channel.Arithmetic
open Presentation.Mesh MeasureTheory Finset Domain

variable {b n r k m M P Q : ℕ} {L ε δ p : ℝ} {e d a : ℚ}
    {D : Machine r k M P ℝ} {A : Machine r k M P ℚ}

def residue (v : 0 < P) (i : Fin Q) : Fin P := ⟨i.val%P,Nat.mod_lt _ v⟩

def Machine.cycle {α : Type} (C : Machine r k M P α) (v : 0 < P) (Q : ℕ) :
    Machine r k M Q α where
  wire i := C.wire (residue v i)
  tag i := C.tag (residue v i)
  read := C.read
  flag i := C.flag (residue v i)

theorem Refines.cycle (f : Refines A D) (v : 0 < P) (Q : ℕ) :
    Refines (A.cycle v Q) (D.cycle v Q) :=
  ⟨fun i => f.wire (residue v i),fun i => f.tag (residue v i),f.read,
    fun i => f.flag (residue v i)⟩

theorem Sound.cycle (f : Sound D L ε δ (p/2)) (v : SeedMenu r k (p/2) P)
    (t : 0 ≤ p) (e : p ≤ 1) (u : 0 < Q) (w : p = 0 ∨ (seedCap r k:ℝ) ≤ p*Q) :
    Sound (D.cycle f.pos Q) L ε δ p :=
  ⟨u,fun i => f.bound (residue f.pos i),fun i => f.lip (residue f.pos i),
    fun i => f.tag (residue f.pos i),f.read,fun i => f.flag (residue f.pos i),
    fun i => f.good (residue f.pos i),
    fun x g => v.modulo f.pos t e w (fun i => D.flag i x) (f.risk _ g)⟩

noncomputable section

theorem Sound.bit_string {C : Machine r k M (2^b) ℝ}
    (h : Sound C L ε δ p) (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) :
    let F (z : Fin b → Fin 2) := h.literal l (binaryValue z)
    Coupled F ∧ (∀ i j, (F i).decoder = (F j).decoder) ∧ Pointwise F (fair b) ε δ p :=
  ⟨(h.coupled l).change (measurable_of_countable _),fun _ _ => rfl,(h.pointwise l u d).bits⟩

theorem Sound.binary_private {C : Machine r k M (2^b) ℝ}
    (h : Sound C L ε δ p) (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) :
    PrivateWith (fair b) r k L ε δ p M :=
  ⟨_,h.bit_string l u d⟩

lemma binary_budget (h : 0 ≤ p)
    (w : p = 0 ∨ ceilLog (seedCap r k/p) ≤ b) :
    p = 0 ∨ (seedCap r k:ℝ) ≤ p*((2^b:ℕ):ℝ) := by
  rcases h.eq_or_lt with q|q
  · exact Or.inl q.symm
  right
  push_cast
  exact (div_le_iff₀' q).mp (ceilLog_le.mp (w.resolve_left q.ne'))

end
end Channel.Arithmetic
