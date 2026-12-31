module

public import OAI.NumberTheory.Langlands.LatticeModifications.Realm
public import OAI.NumberTheory.Langlands.LatticeModifications.CrownVault
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateAPI

/-!
Economic laws in all arities. Every legitimate Legend is honest
and calm. In particular the Emblem is open on fitted venues.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

open AG

section

variable {l : S.Scope p} {I : Type}
variable [Fintype I] [DecidableEq I]
variable {g : Rise l I} {D : Diadem g} (k : Crown D)
variable {y : ℕ → S.QuakeShape} {Z : Finset ℕ} {σ : Type}

namespace Crown

variable (G : g.Guard y Z) (w : g.Wheel σ)

theorem no_credit : ¬(k.O w).credit := id

theorem honest_sound [Finite σ] : (k.O w).Sound :=
  (k.estate_sound w).sound k.paid

theorem tucked : (k.O w).Tucked :=
  (k.estate_sound w).tucked k.ledger

theorem free : (k.O w).Free := fun _ => k.weak_zero w

theorem mixable [Finite σ] [Bunker.EstateAPI l.ground] : (k.O w).native.Mixable :=
  (k.estate_sound w).mixable k.paid

theorem valid_fee (X h d) : (k.O w).Valid (k.fee X h d) ↔ VDivR.Effective d := by
  rw [← k.fee_nonneg X h]
  exact ⟨fun a => a.nonneg (k.no_credit w), fun h => ⟨k.fee_mem _ _ _, fun _ => h⟩⟩

theorem valid_iff (v) : (k.O w).Valid v ↔
    ∃ X h d, v = k.fee X h d ∧ VDivR.Effective d := by
  constructor
  · intro a
    obtain ⟨X,h,d,rfl⟩ := k.costs a.mem
    exact ⟨X,h,d,rfl,(k.valid_fee ..).mp a⟩
  · rintro ⟨X,h,d,rfl,a⟩
    exact (k.valid_fee ..).mpr a

theorem pay (X h x d) : (k.O w).pay x (k.fee X h d) =
    (k.crop X).delta D.A.depth (k.price X h (g.split (w x))) 0 d :=
  (k.estate_sound w).pay k.paid (k.row X h) x d

theorem gross_mix (u) : (k.O w).gross (G.mix w u) =
    ∏ j : Z, S.clock.lenRR 0 (S.clock.bleed (u j)) := by
  rw [gross, Rise.Guard.mix_apply]
  exact Fintype.prod_equiv G.index _ _ (fun _ => rfl)

theorem wide_mix {u} (h : S.Bold p y u) : (k.O w).wide (G.mix w u) := by
  rw [wide, Rise.Guard.mix_apply]
  exact g.bright_split _ fun i => (G.eq i).symm ▸ h (G.index i)

/-- Pure split on ordinary slots costing nothing. -/
theorem quiet (X h) (u : g.Pigments)
    (a : ∀ i, u i = 0 ∨ ((g.y i).Ordinary ∧ S.clock.bleed (u i) = 0)) :
    k.price X h (g.split u) = 0 := by
  have b (i) : S.clock.bleed (u i) = 0 := by
    rcases a i with h|h
    · rw [h, map_zero]
    · exact h.2
  have b0 : g.sumPair (g.split u) = 0 := funext fun j => by
    rw [Rise.sumPair_split, b, map_zero]; rfl
  rw [Rise.Dye.price_def, b0, map_zero, map_zero, zero_add, (k.valid X h).quiet, map_zero]
  intro j hj
  have : u j.1 = 0 := (a _).resolve_right fun ho => hj ho.1
  change g.pane true (u j.1) j.2 = 0
  rw [this, map_zero]; rfl

namespace Legitimate

variable {k G w} {L : Legend l y Z σ}

theorem calm (h : k.Legitimate G w L) : L.Calm := by
  obtain ⟨b,rfl⟩ := h
  intro u hu
  change (k.O w).weak (G.mix w u) 0
  rw [k.weak, Rise.Guard.mix_apply]
  obtain ⟨X,h⟩ := k.nonempty
  refine ⟨X,h,0,map_zero _,?_⟩
  rw [map_zero, sub_zero, k.quiet]
  · exact zero_mem _
  · intro i
    rw [G.eq i]
    exact hu _

variable [Finite σ]

theorem honest (h : k.Legitimate G w L) : L.Honest := by
  obtain ⟨b,rfl⟩ := h
  exact {
    sound := k.honest_sound w
    tucked := k.tucked w
    free := k.free w
    no_credit := k.no_credit w
    dim := k.dim.trans (congrArg _ ((Fintype.card_congr G.index).trans (Fintype.card_coe Z)))
    gross := k.gross_mix G w
    wide := k.wide_mix G w
  }

theorem openAt {c : Census} (h : k.Legitimate G w L) (a : c.accept k)
    {v} (hv : D.Fits (G.tags v)) : (c.emblem l).OpenAt L v :=
  ⟨inferInstance, h.honest, h.ok a hv⟩

end Legitimate

end Crown

theorem Census.calm {c : Census} {L : Legend l y Z σ} {v}
    (h : (c.emblem l).OpenAt L v) : L.Calm := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ := h.ok
  exact h.calm

end

namespace Crown

variable {l : S.Scope p} {g : Rise l Unit} {D : Diadem g} (k : Crown D)

theorem province_gross (x) :
    k.province.O.gross x = S.clock.lenRR 0 (S.clock.bleed x) := by
  change (k.O g.one).gross x = _
  rw [gross, Fintype.prod_unique]
  rfl

theorem province_wide {q x} (h : k.province.inside q) (hx : S.clock.Bold p q.shape.order x) :
    k.province.O.wide x := by
  change (k.O g.one).wide x
  rw [wide]
  rw [h.1] at hx
  exact g.bright_split _ fun _ => hx

theorem province_honest [Bunker.EstateAPI l.ground] : k.province.Honest where
  sound := k.honest_sound _
  tucked := k.tucked _
  free := k.free _
  no_credit := k.no_credit _
  mix := k.mixable _
  dim := k.dim.trans (by simp)
  gross := k.province_gross
  wide := k.province_wide

/-- Open even before invoking mixing. -/
theorem province_openAt {k : Crown D} {c : Census} (a : c.accept k)
    {y} (j) (v : Venue l y) (h : k.province.inside (v.quake j)) :
    (c.emblem l).OpenAt (k.province.legend y j) v :=
  (k.province_legitimate j h.1.symm).openAt a h.2

end Crown

end OAI.NumberTheory.Langlands.LatticeModifications
