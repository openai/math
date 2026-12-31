module

public import OAI.NumberTheory.Langlands.AbelSbBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open scoped Ac
variable {C : Ac} [Abel C] {D : Type}

/-- Family of cuts at admissible offsets (e.g. yaws shifted from an actual yaw).
No preorder requirements on D at this point. -/
structure Booth (D : Type) (X : C) where
  admits : D → Prop
  cut : D → Bool → Sb X

variable {X Y Z : C}

/-- Congestion toll. Cut preservation with paid offset. Think:
the target join over offsets `b` with `R b a`. But these are subobjects
of an ambient category which needn't have infinitary joins, so test
against any upper bound. Seriality ensures at least one admissible
target to witness travel (used when moving through transfer matrices). -/
structure Toll (R : D → D → Prop) (x : Booth D X) (y : Booth D Y)
    (k : Bool) (f : Mor X Y) : Prop where
  serial {a} : x.admits a → ∃ b, y.admits b ∧ R b a
  send {a} : x.admits a → ∀ c {U : Sb Y},
    (∀ b, y.admits b → R b a → y.cut b (c||k) ≤ U) → f.push (x.cut a c) ≤ U

namespace Toll
variable {R : D → D → Prop} {x : Booth D X} {y : Booth D Y} {z : Booth D Z}
variable {k l : Bool} {f : Mor X Y}

lemma direct (h : ∀ a, x.admits a →
    ∃ b, y.admits b ∧ R b a ∧ ∀ c, f.push (x.cut a c) ≤ y.cut b (c||k)) :
    Toll R x y k f where
  serial ha := by obtain ⟨b,hb,r,_⟩ := h _ ha; exact ⟨b,hb,r⟩
  send ha c _ he := by
    obtain ⟨b,hb,r,hf⟩ := h _ ha
    exact (hf c).trans (he b hb r)

lemma seq {g : Mor Y Z} (hf : Toll R x y k f) (hg : Toll R y z l g)
    (rt : ∀ {a b c}, R a b → R b c → R a c) :
    Toll R x z (k||l) (f ≫ₐ g) where
  serial ha := by
    obtain ⟨b,hb,r⟩ := hf.serial ha
    obtain ⟨c,hc,s⟩ := hg.serial hb
    exact ⟨c,hc,rt s r⟩
  send ha c U h := by
    rw [Mor.seq_push, Mor.push_le_iff]
    apply hf.send ha c
    intro b hb r
    rw [← Mor.push_le_iff]
    apply hg.send hb
    intro d hd s
    rw [Bool.or_assoc]
    exact h d hd (rt s r)

lemma soft (hf : Toll R x y true f) (le : ∀ b, y.admits b → y.cut b true ≤ y.cut b false) :
    Toll R x y false f where
  serial := hf.serial
  send ha c U h := by
    apply hf.send ha
    intro b hb r
    refine le_trans ?_ (h b hb r)
    cases c
    · exact le b hb
    · exact le_rfl

lemma add {g : Mor X Y} (hf : Toll R x y k f) (hg : Toll R x y k g) :
    Toll R x y k (f+g) where
  serial := hf.serial
  send ha c U h := by
    have pf := Mor.push_le_iff.mp (hf.send ha c h)
    have pg := Mor.push_le_iff.mp (hg.send ha c h)
    rw [Mor.push_le_iff]
    intro a ea
    change (f+g) a ∈ U
    rw [Mor.add_apply]
    exact U.add_mem (pf ea) (pg ea)

variable {X' Y' : C} {x' : Booth D X'} {y' : Booth D Y'}
  {u : Mor X X'} {v : Mor Y Y'} {g : Mor X' Y'}

/-- Exact booth change (potentially noninvertible if no admissible offsets). -/
structure Slide (x : Booth D X) (x' : Booth D X') (u : Mor X X') : Prop where
  adm {a} : x.admits a ↔ x'.admits a
  monic {a} : x.admits a → u.Monic
  carries {a} : x.admits a → ∀ c, u.push (x.cut a c) = x'.cut a c

theorem slide (hu : Slide x x' u) (hv : Slide y y' v)
    (sq : f ≫ₐ v = u ≫ₐ g) : Toll R x y k f ↔ Toll R x' y' k g := by
  constructor
  · intro hf
    constructor
    · intro a ha
      simpa only [hv.adm] using hf.serial (hu.adm.mpr ha)
    · intro a ha c U h
      have ea := hu.adm.mpr ha
      rw [← hu.carries ea, ← Mor.seq_push, ← sq, Mor.seq_push, Mor.push_le_iff]
      apply hf.send ea
      intro b hb r
      rw [← Mor.push_le_iff, hv.carries hb]
      exact h b (hv.adm.mp hb) r

  · intro hg
    constructor
    · intro a ha
      simpa only [hv.adm] using hg.serial (hu.adm.mp ha)
    · intro a ha c U h
      have ea := hu.adm.mp ha
      obtain ⟨_, hb0, _⟩ := hg.serial ea
      have mono := hv.monic (hv.adm.mpr hb0)
      rw [← mono.push_le_push, ← Mor.seq_push, sq, Mor.seq_push, hu.carries ha]
      apply hg.send ea
      intro b hb r
      have eb := hv.adm.mpr hb
      rw [← hv.carries eb]
      exact v.push_mono (h b eb r)

end Toll

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
