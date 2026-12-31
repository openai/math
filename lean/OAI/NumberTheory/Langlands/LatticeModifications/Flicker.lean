module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrownGlint
public import OAI.NumberTheory.Langlands.LatticeModifications.Census.Sparking
import OAI.NumberTheory.Langlands.LatticeModifications.CrownSeat

/-! Sparking from partnering. Identify voltage via toll exactly. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

namespace Crown

open Shape.Rattle FieldSetup.Scope.Quake Exchange

private theorem fig_sum {l : S.Scope p} (q : l.Quake) {x y} (ne : x ≠ y)
    (d) (w : S.clock.Panel → ℝ) :
    ∑ j, w j * q.vfig x y d j =
      w (.inl x) * (-d.swap.offset (q.shape.step y) (q.shape.step x)
        (q.tag (.inl y)) (q.tag (.inl x))) +
      w (.inl y) * d.offset (q.shape.step x) (q.shape.step y)
        (q.tag (.inl x)) (q.tag (.inl y)) := by
  suffices ∀ a b : ℝ, (∑ j, w j *
      (if j = .inl y then b else if j = .inl x then a else 0)) =
      w (.inl x) * a + w (.inl y) * b from this _ _
  intro a b
  trans ∑ j, ((if j = .inl x then w j * a else 0) + if j = .inl y then w j * b else 0)
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j = .inl y
    · simp [h, Ne.symm ne]
    simp [h]
  · simp [Finset.sum_add_distrib]

variable {l : S.Scope p} {I : Type}
variable [Fintype I] [DecidableEq I]
variable {g : Rise l I} {D : Diadem g} {o : D.Opens}
variable {z : g.Tags} (x : g.Sites z)

private lemma pay_toll
    (H : (D.rattle o).Hot) (d : S.ChangeSquare p)
    (sash : H.Sashed (Rise.strings g.base x) (Rise.strings g.top x) d)
    (spec : (g.quake z H.i).AtVoltage (x H.i) ((g.quake z H.i).vchg (x H.i)))
    (w : g.Panel → ℝ) :
    H.toll (g.scene g.base z) d (g.width _ w) =
      ∑ j, w (H.i, j) * (g.quake z H.i).vchg (x H.i) j := by
  obtain ⟨i,a,h⟩ := H
  obtain ⟨b,rfl⟩ := D.rattle_pivot o h
  simp only [Hot.Sashed, Hot.toll] at sash ⊢
  rw [Rise.width_apply, Rise.width_apply, D.rattle_left, D.rattle_right]
  rw [D.rattle_left, D.rattle_right] at sash
  suffices wrap : (g.quake z i).Wraps (x i) b.x b.y d by
    rw [spec.flip b.adjacent wrap, fig_sum _ b.ne d (fun j => w (i,j))]
    rfl
  -- Identify the four corners of the sash.
  have m : ((D.rattle o).tip i).fst h = b.fst false := b.tip_fst (D.tiltable o i)
  have n : ((D.rattle o).tip i).snd h = b.snd false := b.tip_snd (D.tiltable o i)
  rw [m, n] at sash
  have p₁ : pos ((g.quake z i).arr false) b.x = b.fst false :=
    (Equiv.symm_apply_eq _).mpr (b.leg_fst false).symm
  have p₂ : pos ((g.quake z i).arr false) b.y = b.snd false :=
    (Equiv.symm_apply_eq _).mpr (b.leg_snd false).symm
  have p₃ : pos ((g.quake z i).arr true) b.y = b.fst true :=
    (Equiv.symm_apply_eq _).mpr (b.leg_fst true).symm
  unfold Wraps src Exchange.dst
  rw [p₁, p₂, p₃]
  exact sash

private theorem pay_all (d : (D.rattle o).Hot → S.ChangeSquare p)
    (sash : ∀ H : (D.rattle o).Hot,
      H.Sashed (Rise.strings g.base x) (Rise.strings g.top x) (d H))
    (spec : ∀ i, (g.quake z i).AtVoltage (x i) ((g.quake z i).vchg (x i)))
    (w : g.Panel → ℝ) :
    ∑ H : (D.rattle o).Hot, H.toll (g.scene g.base z) (d H) (g.width _ w) =
      ∑ j, w j * (g.quake z j.1).vchg (x j.1) j.2 := by
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_of_injective Hot.i (fun _ _ => Hot.ext) _ _ ?_
    (fun H => pay_toll x H _ (sash H) (spec _) w)
  intro i hi
  have n : (g.y i).Ordinary := by
    apply (D.rattle_none o i).mp
    cases e : ((D.rattle o).tip i).info
    · rfl
    · exact (hi ⟨⟨i,_,e⟩,rfl⟩).elim
  simp [(spec i).ordinary n]

end Crown

theorem Census.Mates.sparking {c : Census} {q : Kollege}
    (h : c.Mates q) (sound : ∀ R, q.Sound R)
    (spec : ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      {l : S.Scope p} (a : l.Quake), a.Legal → ∀ x, a.AtVoltage x (a.vchg x)) :
    c.Sparking where
  sparks {_F} _ _ {_S _p l I} _ _ {g D k} hk {z} fit legal X hx x d w := by
    obtain ⟨t,a,r⟩ := h hk
    have act : D.A.Active (g.scene g.base z) D.stamp.t := D.stamp.active _ _ _ _ fit
    obtain ⟨y,δ,tie,sash,fee⟩ := (sound _).voltage a X ((r.active X).mp hx) act
      (fun j => (D.rattle_tag k.opens z j).symm) (g.costume _ x) d
    have e : (g.costume _ x).strings = Rise.strings _ x := Scene.costume_strings _ _
    rw [e] at tie sash
    erw [Crown.strings_of_tied (k := k) (sound _) a fit x y tie] at sash
    rw [← (k.cal fit X).reads _ _ _ e, r.color, Diadem.Header.color_right, fee]
    exact Crown.pay_all x δ sash (fun i => spec _ (legal i) _) _

end OAI.NumberTheory.Langlands.LatticeModifications
