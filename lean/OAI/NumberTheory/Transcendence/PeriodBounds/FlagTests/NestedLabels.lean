module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.LatticeTracks

/-!
# Nested shared labels

Relabeling consistency when controlling taps hit all target taps
(as suggested also at *Arithmetic estimates* L4289). With tap independence it gives
permutation control. Also template coordinate consistency results.
See Ride for credits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit
open Matrix Filter

lemma TileEquivalent.control {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : ValuationType} {t a b c d : ℝ} (p : Taps a d) (q : Taps b c)
    (h : ∀ j, ∃ i, p.site i = q.site j)
    (e : Equiv.Perm (X × Y)) (he : ∀ z, (e z).1 = z.1) :
    TileEquivalent f t (((p.tile X).prod (q.tile Y)).rows e.symm)
      ((p.tile X).prod (q.tile Y)) := by
  classical
  choose i w using h
  let σ (x : X) : Equiv.Perm Y := Equiv.ofBijective (fun y => (e (x,y)).2)
    (Finite.injective_iff_bijective.mp fun y z h =>
      (Prod.mk.inj (e.injective (Prod.ext ((he (x,y)).trans (he (x,z)).symm) h))).2)
  let g : Equiv.Perm ((p.J → X) × (q.J → Y)) := {
    toFun := fun z => (z.1, fun j => σ (z.1 (i j)) (z.2 j))
    invFun := fun z => (z.1, fun j => (σ (z.1 (i j))).symm (z.2 j))
    left_inv := fun _ => Prod.ext rfl (funext fun _ => Equiv.symm_apply_apply ..)
    right_inv := fun _ => Prod.ext rfl (funext fun _ => Equiv.apply_symm_apply ..)
  }
  refine TileEquivalent.iso g ?_ rfl ?_
  swap
  · rintro z ⟨r,s⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
    change (p.tile X).gen.mat (e (x,y)).1 r *
        (q.tile Y).gen.mat (σ x y) (fun j => σ (r (i j)) (s j)) =
      (p.tile X).gen.mat (e.symm (e (x,y))).1 r *
        (q.tile Y).gen.mat (e.symm (e (x,y))).2 s
    rw [Equiv.symm_apply_apply,he,p.mat_tile]
    split
    · subst r
      simp [Taps.mat_tile,funext_iff]
    · rw [zero_mul,zero_mul]
  · intro _ _ _ hz
    exact ⟨hz.1, fun j h => congrArg₂ (fun x y => σ x y)
      (hz.1 (i j) (h.trans (w j).symm)) (hz.2 j h)⟩

variable {ι : Type}

lemma Fountain.ghz_ctrl [OperatorBounds] {C : PriceSystem ι} (h : Fountain C) {X Y : Safe C.mood}
    (e : ∀ i, (X i × Y i) ≃ (X i × Y i)) (he : ∀ i z, (e i z).1 = z.1)
    (hX : X.Warm) (hY : Y.Warm)
    {a b c d : ℝ} (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) :
    run (AdmissibleGate.perm e) (C.ghz X a d ⊠ C.ghz Y b c) = C.ghz X a d ⊠ C.ghz Y b c := by
  let q := Taps.rich ∅ hb
  let p := Taps.rich q.palette (ha.trans (hb.trans hc))
  have k := h.prod (h.allShared hX p) (h.allShared hY q)
  refine Zone.ext ((h.relabel e k).trans ((Track.lat_dub C ?_).trans k.symm))
  refine .of_forall fun i => TileEquivalent.control (p.scale _ (C.step_pos i).le)
    (q.scale _ (C.step_pos i).le) ?_ (e i) (he i)
  intro j
  obtain ⟨l,e⟩ := (p.mem_palette _).mp
    (Taps.rich_mem _ ((q.mem_palette (q.site j)).mpr ⟨j,rfl⟩)
      (ha.trans (q.le_site j)) ((q.site_le j).trans hc))
  exact ⟨l, congrArg (· * C.step i) e⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
