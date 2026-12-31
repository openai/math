module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Dye
public import OAI.NumberTheory.Langlands.Meter.Proj

/-!
# Ledger cells as length probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Salary

open Down Spindle
open scoped Ac

variable {G : Ac} [Abel G]

/-- Central natural idempotent. -/
structure DyeIdem (e : (X : G) → Mor X X) : Prop where
  dye : Dye e
  idem (X) : e X ≫ₐ e X = e X

namespace DyeIdem

variable {e : (X : G) → Mor X X} (h : DyeIdem e) {X Y : G}

include h

lemma push (f : Mor X Y) :
    f.push (e X).range = f.range ⊓ (e Y).range := by
  rw [← Mor.range_seq, h.dye f, Mor.range_seq]
  refine le_antisymm (le_inf (Dye.keeps h.dye _) ((Mor.push_mono _ le_top).trans_eq
    (Mor.push_top _))) ?_
  rintro y ⟨hy,z,rfl⟩
  exact ⟨_,hy,by rw [← Mor.seq_apply,h.idem]⟩

variable [Measured G]

/-- Rank on the component. -/
def lenProbe (h : DyeIdem e) : Length G ℝ where
  toFun X := rk (e X).range
  nonneg _ := (len G).sb_nonneg _
  zero := by
    rw [(IsZeroA.zero G).eq_from (e 0)]; simp [Sb.rk_bot]
  add {X Y Z i p} s := by
    simp only [Sb.rk_eq]
    rw [← Length.sb_push_add _ p, h.push, s.epic.range, top_inf_eq,
      ← s.exact.range, inf_comm, ← h.push, Length.sb_push_monic _ s.monic, add_comm]

lemma lenProbe_sb (U : Sb X) : h.lenProbe.sb U = rk (U ⊓ (e X).range) := by
  calc
    _ = rk (e U.obj).range := rfl
    _ = rk (U.incl.push (e U.obj).range) := ((len G).sb_push_monic U.incl_monic _).symm
    _ = _ := by rw [h.push,U.range_incl]

end DyeIdem

variable {C : Ac} [Abel C] [Measured C] {R : Type} [MeasurableSpace R]
  {F : AF G C} {X : G} {Y : C}

/-- Ledger systems on columns lifted through the shell lens. -/
structure Silver (x : Lens F X Y) (l : ∀ c : Col, Meter (Sb (c.eval Y)) R) : Prop where
  exact : F.Exact
  faith : F.Faithful
  stock : Stock X
  one (P) : ∃ U, x.cut U = (l .one).cell P
  splits (c U) : (l c).Splits ((x.col c).cut U)
  prod (c d P) : (l (c.plus d)).cell P = ((l c).cell P).prod ((l d).cell P)

variable {x : Lens F X Y} {l : ∀ c : Col, Meter (Sb (c.eval Y)) R}
  (h : Silver x l) {P : Set R} (p : MeasurableSet P)

include h p

lemma Silver.proj (c : Col) : (l c).proj P = array ((l .one).proj P) c := by
  induction c with
  | zero => exact (IsZeroA.zero C).eq_from _
  | one => rfl
  | plus c d left right =>
    rw [array, ← left, ← right]
    apply Mor.ext
    intro v
    rw [(l _).proj_eq_iff p,h.prod,h.prod]
    change El (bip (c.eval Y) (d.eval Y)) at v
    change (bip.map ((l c).proj P) ((l d).proj P)).act v ∈ ((l c).cell P).prod ((l d).cell P) ∧
      v - (bip.map ((l c).proj P) ((l d).proj P)).act v ∈ ((l c).cell Pᶜ).prod ((l d).cell Pᶜ)
    have fst := ((l c).proj_eq_iff p (x := bip.fst.act v)).mp rfl
    have snd := ((l d).proj_eq_iff p (x := bip.snd.act v)).mp rfl
    simpa [bip.map_apply] using And.intro (And.intro fst.1 snd.1) (And.intro fst.2 snd.2)

lemma Silver.minted :
    ∃ e : (Z : G) → Mor Z Z, DyeIdem e ∧
      ∀ c, (x.col c).send (x.col c) (e _) = (l c).proj P := by
  obtain ⟨U,u⟩ := h.one P
  obtain ⟨V,v⟩ := h.one Pᶜ
  have comp : IsCompl U V := by
    have k := (l .one).cell_isCompl p
    rw [isCompl_iff]
    rw [disjoint_iff,codisjoint_iff]
    constructor <;> apply x.cut_injective h.faith
    · rw [Lens.cut_inf _ h.exact, u, v, k.inf_eq_bot,Lens.cut_bot]
    · rw [Lens.cut_sup _ h.exact, u, v, k.sup_eq_top,Lens.cut_top]
  let f := Sb.project _ _ comp
  have base : x.send x f = (l .one).proj P := by
    have c := congrArg (x.send x) (Sb.project_add_symm comp)
    rw [Lens.send_add,Lens.send_aid] at c
    symm
    apply Meter.proj_eq_of_range _ p
    · rw [← Lens.cut_range _ _ h.exact,Sb.range_project,u]
    · erw [← c, add_sub_cancel_left,
        ← Lens.cut_range _ _ h.exact,Sb.range_project,v]
  have dy : Dyable f := dyable_reflect h.exact h.faith x f (fun c W ↦ by
    rw [base, ← h.proj p]
    exact Mor.sends_iff_push.mp ((h.splits c W).proj_sends P))
  obtain ⟨e,d,t⟩ := dy.extends_to h.stock
  have j := Dye.ext (d.seq d) d h.stock (by simp [t,f])
  refine ⟨e,⟨d,fun Z ↦ congrFun j Z⟩, fun c ↦ ?_⟩
  rw [d.col,t,Lens.send_array,base,h.proj p c]

lemma Silver.length [Measured G] (t : TightAF F) :
    ∃ b : Length G ℝ, ∀ c U,
      b.sb U = rk ((x.col c).cut U ⊓ (l c).cell P) := by
  obtain ⟨e,i,s⟩ := h.minted p
  refine ⟨i.lenProbe, fun c U ↦ ?_⟩
  rw [i.lenProbe_sb, ← t.cut_rk (x.col c), Lens.cut_inf _ t.exact,
    Lens.cut_range (x.col c) _ t.exact,s,Meter.proj_range]

end OAI.NumberTheory.Langlands.FundamentalCurve.Salary
