module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Saturate
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-!
# The league earns full barometer
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open PIT Supply LongBridge Mandate Filter

-- Read an annual subobject through the optic identification. First read
-- in air at both lamps, then use the Year reduction square.
section Read

open scoped Ac

section

variable [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {p : I → PIT.Film} {q : J → PIT.Film} {H : I → Heart} {K : J → Heart}
  {R : Relay U p V q} {L : LightPath p H} {M : LightPath q K}
  {X : (haze U p).world} {Y : (haze V q).world} {π : Mor Y (R.af X)}
  {x : (glass U H).C} {y : (glass V K).C}
  {s : Sq X (L.beam U x)} {t : Sq Y (M.beam V y)}

private lemma optic_read (h : R.Optic L M s t π) (P : Sb x) (Q : Sb y) :
    Q ≤ (R.step L M).atSub h.iso.symm P ↔
      π.push (t.pull ((M.beam V).sub Q)) ≤ R.af.sub (s.pull ((L.beam U).sub P)) := by
  rw [R.exact.sub_sq_pull, ← h.square.push_le_iff]
  have c := (R.compare L M).push_sub P
  rw [(R.step_exact L M).seq_sub, (L.beam_exact U).seq_sub] at c
  rw [← c, Mor.seq_push]
  rw [(R.comp L M x).hom_monic.push_le_push, ← (M.beam_exact V).sub_push,
      (M.beam_faithful V).sub_le_sub]
  rw [AF.atSub, h.iso.symm.push_eq_pull]
  exact Mor.push_le_iff.symm

private lemma optic_le (h : R.Optic L M s t π) {P : Sb x} {Q : Sb y} {W : Sb Y}
    (record : t.pull ((M.beam V).sub Q) ≤ W ⊔ t.lo)
    (read : π.push W ≤ R.af.sub (s.pull ((L.beam U).sub P))) :
    Q ≤ (R.step L M).atSub h.iso.symm P := by
  rw [optic_read, Mor.push_le_iff]
  apply record.trans
  apply sup_le (Mor.push_le_iff.mp read)
  rw [← h.lo]
  apply Mor.pull_mono
  apply AF.sub_mono
  apply Sq.lo_le_pull

end

variable [Serre.Available.{0}]
  {I : Type} {M : Machine I} {U : UFrame I} {p q : Lamps M}
  {c : Curtain p q} {a : Batch M.N} {v : Vault p}

private lemma Glass.cut_slit (g : Glass U c) (fit : (plank U q).ok (glow q a))
    (Y : ∀ i, Sb (glow q a i)) :
    (g.slit fit).pull
      ((g.path.beam U).sub (((plank U q).totalIso _ fit).hom.pull
        ((plank U q).sub _ Y))) =
      (wheel U q).fuse.cut Y := by
  rw [g.path.beam_exact U |>.sub_pull, LightPath.beam_sub, slit, Sq.epi_pull,
    ← Mor.seq_pull]
  change ((g.kit fit).hom ≫ₐ (g.kit fit).inv).pull
      ((wheel U q).fuse.cut fun i => (AF.id _).sub (Y i)) = _
  simp

variable {g : Glass U c}

private lemma Ray.read (r : Ray g v a)
    (faith : g.α.Faithful) (K : Sb (meal U q a)) (Q : Sb (v.cash U a))
    (same : g.α.atSub r.iso K = Q)
    (X : ∀ i, Sb (glow p a i))
    (h : r.good.sq.pull ((light U (bulbs p)).sub Q) ≤
       (wheel U p).fuse.cut X ⊔ r.good.sq.lo)
    (Y : ∀ i, Sb (glow q a i))
    (red : ∀ᶠ i in U.f, (c i).Reduces (X i) (Y i)) :
    ((plank U q).totalIso _ r.fits).hom.push K ≤ (plank U q).sub _ Y := by
  rw [Mor.push_le_iff, ← faith.atSub_le_iff r.iso, same]
  refine optic_le r.optic h ?_
  rw [Glass.cut_slit, Curtain.Down.drain]
  apply le_of_eq
  refine Eq.trans (Fuse.cut_push _ (X := glow p a)
    (Y := fun i => (c.clean i).incl (glow q a i)) _ X).symm ?_
  refine Eq.trans ?_ (g.down.annual.cut Y).symm
  change (wheel U p).fuse.cut _ =
    (wheel U p).fuse.cut (fun i => (c.clean i).incl.sub (Y i))
  apply Fog.cut_congr
  filter_upwards [red, g.down.clean_eventually] with i e h
  rw [h]
  exact e

end Read

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {M : Machine I} {P : Site l y}

variable {r : Cab M P} {c : CurtainFor r} {j : ℚ}

variable [Serre.Available.{0}]

namespace League

variable [ShadeTools]

private lemma sat (h : League r c j) : h.toGlass.α.SaturatedEmbedding :=
  h.down.α_sat h.clear h.fac h.full

private lemma lift (h : League r c j)
    (Z : Qty → (a : Batch M.N) → Worth.Mask S → Sb (cash r a)) :
    ∃ B : Book r, ∀ x a (ρ : Ray h.toGlass (vault r) a) m,
      h.toGlass.α.atSub ρ.iso (B.k x a m) = Z x a m := by
  classical
  have : ∀ x a m, ∃ k, ∀ ρ : Ray h.toGlass (vault r) a,
      h.toGlass.α.atSub ρ.iso k = Z x a m := by
    intro x a m
    by_cases t : Ray h.toGlass (vault r) a
    · obtain ⟨k,E⟩ := h.sat.atSub_surj t.iso (Z x a m)
      exact ⟨k, fun _ => E⟩
    · exact ⟨⊥, fun b => (t b).elim⟩
  choose k E using this
  exact ⟨⟨k⟩, fun x a ρ m => E x a m ρ⟩

/-- Every charter has an actual receipt. -/
lemma shines [Strike] (h : League r c j) : Shines r c j := by
  let := h.ci
  have : LengthComplete (till r.U r.lamp).C :=
    inferInstanceAs (LengthComplete (r.U.ranked (fun i => ((bulbs r.lamp) i).Short.C)).cat)
  have faith := h.sat.faithful
  obtain ⟨B, eff⟩ := h.lift (fun x a => effective (pre r j x a))
  obtain ⟨B₀,raw⟩ := h.lift (pre r j)
  refine shines_of_merit r c ⟨B,B₀,h.toFair, ?_, ?_⟩
  · constructor
    · intro x a ys m k w z
      have wx : Admitted r j x a k := ⟨w, ys, m, z⟩
      exact (revenue_across h.toGlass.scales _ (eff x a (h.ray wx))).mpr (h.locals wx).revenue
    · intro x a ys n k x' a' ys' n' k' w z w' z' _ _ f m
      have wx : Admitted r j x a k := ⟨w, ys, n, z⟩
      have wx' : Admitted r j x' a' k' := ⟨w', ys', n', z'⟩
      change (mealMap r.U r.bare.lamp f).push (B.k x a m) ≤ B.k x' a' m
      rw [← faith.atSub_le_iff (h.ray wx').iso,
        h.sat.exact.atSub_push (h.ray wx).iso, (h.ray wx).natural (h.ray wx') f, eff, eff]
      exact h.sends wx wx' f m
  · intro x a ys mark k w z
    have wx : Admitted r j x a k := ⟨w, ys, mark, z⟩
    have r0 := h.ray wx
    have loc := h.locals wx
    constructor
    · intro m
      rw [← faith.atSub_le_iff r0.iso, raw, eff]
      exact le_effective loc.maskBound.anti _
    · refine ⟨?_, loc.maskBound.mass, ?_⟩
      · intro m n mn
        rw [← faith.atSub_le_iff r0.iso, raw, raw]
        exact loc.maskBound.anti mn
      · intro m
        rw [← h.toGlass.scales.quot_atSub r0.iso, raw]
        exact loc.maskBound.bound m
    · intro Ω pos
      refine ⟨r0, ?_⟩
      change Assembly Ω (fun m => h.toGlass.α.atSub r0.iso (B.k x a m))
        (income r j x k) _
      rw [funext (eff x a r0)]
      exact h.assembly wx pos
    · intro _ m t ht R hR Y red
      obtain ⟨Ω, le, pos⟩ := exists_around m
      exact r0.read faith _ _ (raw x a r0 m) _
        (((h.charter pos).ticket wx).read r0.good le ht R hR) Y red

end League

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
