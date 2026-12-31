module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.CrossPay
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Readout

/-!
# Representatives with a prescribed reading
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

namespace UL

open Filter Topology
variable {N : Type} {u : Ultrafilter N} {L : N → Type}
  [∀ i, Lattice (L i)] [∀ i, Ranked (L i)] [∀ i, Window (L i)]
  {X : Type} [TopologicalSpace X] {m : Mean X}
  {o : ∀ i, L i} {C : Chart (base u o) m}

def Names (C : Chart (base u o) m) (x : ∀ i, L i) (f : X → ℝ) :=
  ∃ p, C.reads p f ∧ Obs p x

namespace Names

variable {x y : ∀ i, L i} {f g : X → ℝ}

theorem zero (C : Chart (base u o) m) : Names C o 0 :=
  ⟨_,C.base,obs_base ..⟩

theorem shift (h : Names C x f) (c) :
    Names C (fun i => roll c (x i)) (fun s => f s + c) := by
  obtain ⟨_,a,b⟩ := h
  exact ⟨_,C.shift a c,b.rolls c⟩

theorem sup (h : Names C x f) (k : Names C y g) :
    Names C (x ⊔ y) (f ⊔ g) := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,d,e⟩ := k
  exact ⟨_,C.sup a d,b.sup e⟩

theorem inf (h : Names C x f) (k : Names C y g) :
    Names C (x ⊓ y) (f ⊓ g) := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,d,e⟩ := k
  exact ⟨_,C.inf a d,b.inf e⟩

variable {F : ∀ i, Clip (L i)} {c : ℝ}


theorem add (h : Names C x f) (r : Reads C (clip u o F) g) (k : ∀ s, g s ≤ c) :
    Names C (fun i => (F i).pre (x i) (roll c (x i))) (f+g) := by
  obtain ⟨_,a,b⟩ := h
  refine ⟨_,?_,b.pre (b.rolls c) F⟩
  have e : f + g ≤ fun s => f s + c := fun s => add_le_add le_rfl (k s)
  simpa [inf_eq_left.mpr e] using r.pre a (C.shift a c)

theorem sub (h : Names C x f) (r : Reads C (clip u o F) g) (k : ∀ s, g s ≤ c) :
    Names C (fun i => (F i).img (x i) (roll (-c) (x i))) (f-g) := by
  obtain ⟨_,a,b⟩ := h
  refine ⟨_,?_,b.img (b.rolls (-c)) F⟩
  have e : (fun s => f s + -c) ≤ f - g := fun s => sub_le_sub_left (k s) _
  simpa [sup_eq_left.mpr e] using r.img a (C.shift a (-c))

theorem change (h : Names C x f) (k : Approx u x y) : Names C y f := by
  obtain ⟨_,a,b⟩ := h
  exact ⟨_,a,b.change k.1 k.2⟩

theorem under (h : Names C x f) (k : Names C y g) (e : f ≤ g) : Under u x y := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,d,t⟩ := k
  exact (b.le_iff t).mp ((C.le_iff a d).mpr e)


theorem approx (h : Names C x f) (k : Names C y f) : Approx u x y :=
  ⟨h.under k le_rfl, k.under h le_rfl⟩

theorem gaps (h : Names C x f) (k : Names C y g) :
    Tendsto (fun i => gap (x i) (y i)) u (𝓝 (m.expect (fun s => max (f s - g s) 0))) := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,d,t⟩ := k
  rw [← C.gap_eq a d]
  exact b.gaps t

theorem cross (h : Names C x f) (k : Names C y 0)
    (r : Reads C (clip u o F) g) :
    Tendsto (fun i => crossPay (F i) (x i) (y i)) u
      (𝓝 (m.expect (fun s => max (f s - g s) 0))) := by
  have z : Names C (fun i => (F i).img (x i) (y i)) ((f-g) ⊔ 0) := by
    obtain ⟨_,a,b⟩ := h
    obtain ⟨_,d,t⟩ := k
    exact ⟨_,r.img a d,b.img t F⟩
  unfold crossPay
  simpa only [Pi.sup_apply, Pi.sub_apply, Pi.zero_apply, sub_zero, sup_assoc, sup_idem]
    using z.gaps k

end Names
end UL
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
