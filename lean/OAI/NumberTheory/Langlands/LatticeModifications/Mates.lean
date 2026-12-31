module

public import OAI.NumberTheory.Langlands.LatticeModifications.Jingle
public import OAI.NumberTheory.Langlands.LatticeModifications.Census
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hdr

/-!
Mate a crown with the tilted header that manufactured its dye.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

variable {l : S.Scope p} {I : Type}
variable [Fintype I] [DecidableEq I]
variable {g : Rise l I} {D : Diadem g} (k : Crown D)

namespace Rise

theorem partialWidth_ribbon (i : I) (d : Bool) (w)
    (p : g.Prism i d w) :
    (g.shape (fun _ => d)).PartialWidth (g.width _ (g.ribbon d i w d)) := by
  intro j
  by_cases e : i = j
  · subst j
    left
    simp only [width_apply, ribbon_apply, panel_fst, panel_snd, and_self,
      ↓reduceIte]
    exact p
  · right
    intro u
    rw [width_apply, ribbon_apply, panel_fst, ite_eq_right]
    exact fun h => e h.2

end Rise

namespace Diadem

variable {h : D.Opens}

theorem rattle_width (w) :
    g.width g.base w ∘ (D.rattle h).perm.symm = g.width g.top w := by
  ext j
  obtain ⟨j,rfl⟩ := (D.rattle h).perm.surjective j
  erw [Function.comp_apply, Equiv.symm_apply_apply, Rise.width_apply,
    Rise.width_apply, D.rattle_perm h]

abbrev Header (D : Diadem g) (h : D.Opens) := (D.rattle h).Hdr D.A

namespace Header

variable (t : D.Header h) {O : Layer (g.shape g.base)} (X : D.A.Cell O)

def color (hx : t.On X) : g.Dye X.farm where
  right := (t.fee X hx).comp (g.width _).toLinearMap

theorem color_right (hx : t.On X) (w) :
    (t.color X hx).right w = t.fee X hx (g.width _ w) := rfl

theorem strip_top (hx : t.On X) (w) :
    (t.color X hx).strip g.top (g.width _ w) = t.right X hx (g.width _ w) := by
  rw [Rise.Dye.strip_top]; rfl

variable {t X}

theorem valid_color (b : D.A.Body) (v : t.Valid) (hx : t.On X) :
    (t.color X hx).Valid := by
  constructor
  · intro w z
    rw [color_right]
    apply v.quiet_fee
    intro i u e
    obtain ⟨p,rfl⟩ := D.rattle_pivot h e
    rw [Rise.width_apply, Rise.width_apply, D.rattle_left h p, D.rattle_right h p]
    exact ⟨z _ p.not_ordinary, z _ p.not_ordinary⟩
  · rintro (_|_) i w p
    · have e : g.ribbon false i w true = 0 := funext fun _ => by simp [Rise.ribbon_apply]
      rw [Rise.Dye.price_def, Rise.sumPair_apply, e, add_zero, map_zero, map_zero, add_zero]
      exact b.partialWidth X (Rise.partialWidth_ribbon _ _ _ p)
    · have e : g.ribbon true i w false = 0 := funext fun _ => by simp [Rise.ribbon_apply]
      rw [Rise.Dye.price_def, Rise.sumPair_apply, e, zero_add]
      apply v.weak X hx
      rw [rattle_width]
      exact Rise.partialWidth_ribbon _ _ _ p

theorem pull_color (b : D.A.Body) (v : t.Valid) (hx : t.On X)
    {P} {Y : D.A.Cell P} (a : X.Arrow Y) :
    t.color Y (hx.next a) = (t.color X hx).pull a.farmMap := by
  ext1
  exact LinearMap.ext fun _ => v.fee_trans b hx a _

end Header
end Diadem

namespace Crown

structure Aligned (t : D.Header k.opens) : Prop where
  valid : t.Valid
  active (X : D.Rig) : k.on X ↔ t.On X.cell
  color (X hx) : k.dye X hx = t.color X.cell ((active X).mp hx)

def Partner (k : Crown D) (q : Kollege) : Prop :=
  ∃ t : D.Header k.opens, q.accept _ _ t ∧ k.Aligned t

theorem graft [ScreenAPI (l.roster I)] (e : D.A.Epoch)
    {h : D.Opens} {t : D.Header h} (v : t.Valid) :
    ∃ m : Crown D, m.epoch = e ∧ m.Aligned t := by
  obtain ⟨X,hx,-⟩ := v.toValid.rig e.body 0
  let m : Crown D := {
    opens := h, epoch := e
    «on» Y := t.On Y.cell
    nonempty := ⟨X,hx⟩
    up := fun hy => hy.mono
    ordinary o Y := v.cool (fun i => (D.rattle_none h i).mpr (o i)) _
    dye Y := t.color Y.cell
    valid _ := Diadem.Header.valid_color e.body v
    compat f hy _ := Diadem.Header.pull_color e.body v hy f.cell
  }
  exact ⟨m,rfl,v,fun _ => Iff.rfl,fun _ _ => rfl⟩

theorem partner [ScreenAPI (l.roster I)] (e : D.A.Epoch) {q : Kollege}
    {h : D.Opens} {t : D.Header h} (a : q.accept _ _ t) (v : t.Valid) :
    ∃ m : Crown D, m.epoch = e ∧ m.Partner q := by
  obtain ⟨m,eq,al⟩ := graft e v
  exact ⟨m,eq,t,a,al⟩

end Crown

def Census.Mates (c : Census) (q : Kollege) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {I : Type} [Fintype I] [DecidableEq I] {g : Rise l I}
    {D : Diadem g} {k : Crown D}, c.accept k → k.Partner q

/-- Reissue using any approved header, same epoch. -/
def Census.Grafts (c : Census) (q : Kollege) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {I : Type} [Fintype I] [DecidableEq I] {g : Rise l I}
    {D : Diadem g} {k : Crown D}, c.accept k → ∀ {t : D.Header k.opens}, q.accept _ _ t →
      ∃ m : Crown D, c.accept m ∧ m.epoch = k.epoch ∧ m.Aligned t

end OAI.NumberTheory.Langlands.LatticeModifications
