module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.ParallelPlus
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Transport.ParallelLift
public import OAI.NumberTheory.Langlands.EN.FixedBay
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.ProbeLimit
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Probe simulation through parallel replication
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Transport
open EN ArithmeticGeometry.Langlands.Adic

section

variable {C : Ac.{0}} [Tensor C] [Rows C] {V : Type} {n : V → ℝ} {S T : LMS.Stage C n}
  {W : World Thick.kit V} {F} (L : Lift W S F)
  {k ρ : PosReal}
  (f : LMS.Resize (S := S.G) 0 k.val T.G)
  (hd : ∀ {A} (x : S.G A), S.ht.d x = 0 → T.ht.d (f x) = 0)
  {v : V}
  (f' : LMS.Resize (S := S.L v) 0 k.val (T.L v))
  (hsolar : ∀ {A} (x : S.G A), f' (S.R v x) = T.R v (f x))
  {Gs Gs' : ℕ → Geo finiteKit}
  {m : GeoUL Thick.family.lens thickDiv Gs W.gen} (d : Site k ρ m)
  {m' : GeoUL Thick.family.lens thickDiv Gs' (W.loc v)} (d' : Site k ρ m')

include hsolar in
private theorem solar (A t) :
    T.R v (d.map L.gen f (anchor d.G A t)) =
    d'.map (L.loc v) f' (anchor d'.G A t) := by
  rw [Site.map, d.rep.anchor, Site.map, d'.rep.anchor, ← hsolar]
  congr 1
  have h := (L.map_sunAt (.loc v) (anchor W.gen (spool A) (t * √ρ / k))).symm
  rw [Solar.map_anchor] at h
  exact h

private lemma good_repeat {Ω : Type} {H : Submodule ℝ (Ω → ℝ)}
    {G : Geo finiteKit} (a : JAction G H) {A : Lab finiteKit}
    (j : ℕ) {x : Ω → State G A} (hx : a.good x) :
    a.good (fun ω => repeatState j (x ω)) := by
  refine tensPi_induct (copies_parts j A)
    (fun _ _ g => a.good (fun ω => g G (fun _ => x ω)))
    (a.const _) (fun _ _ _ _ _ ih => ?_) (fun _ e _ ih => ?_)
  · exact a.tens hx ih
  · exact a.push e ih

variable [UltraResults] [WorldLaw W] [∀ j, IsCone (Gs j)]
  [∀ j, Control (Gs' j)] [∀ j, Split (Gs' j)]
  [ResizeFacts] [Env] {p : ℕ} [Fact p.Prime] [LiftGeo.SolidAPI]
  [ProbeAPI] [FixedBayTheorem]

include d' hsolar in
private theorem satellite
    (chip : ∀ j s, WChip (Gs' j) p .base s) :
    ∃ D : (d.recorder L f hd).Local v p, Nonempty (D.Runtime L f' m' chip) := by
  let := d'.ul.control
  let := d'.ul.split
  let B : FixedBay Thick.U (passiveDiv k ρ) := { Gs := Gs', G := d'.G, L := d'.ul }
  obtain ⟨c, rep⟩ := exists_chip_limit B chip
  let D : (d.recorder L f hd).Local v p := {
    G := d'.G
    rate := d'.rate
    chip := c
    lift := d'.lift (L.loc v) f'
    sun_anchor := solar L f f' hsolar d d' }
  refine ⟨D, ⟨⟨fun _ => .refl _, ?_⟩⟩⟩
  intro Ω _ _ Ξ _ _ r q z t ht
  let A := (Lab.ofFinite Ω).prod (.ofFinite Ξ)
  let x (ω : q.Ω) : State d'.G A :=
    z.ray (c _) (q.pt ω) (t * q.τ ω) ⊗ₑ 0
  let s := passiveDiv k ρ
  let xs (j) (ω : q.Ω) : State (Gs' j) A :=
    (z.zoom (s.T j)).ray (chip j _) (q.pt ω) (t * q.τ ω * s.T j) ⊗ₑ 0
  refine
    { y := fun ω => d'.rep.app (x ω)
      raw := fun j ω => repeatState j (xs j ω)
      vanish := ?_
      terminal := ?_
      good := ?_
      rep := ?_
      tight := ?_
      path := ?_ }
  · intro j u
    dsimp only [xs]
    rw [show q.τ _ = 0 from rfl, mul_zero, zero_mul, (ProbeAPI.straight ..).start,
      zero_tens_zero]
    exact repeatState_zero _
  · intro j i i' E htE h
    change repeatState j ((z.zoom _).ray _ i.val (t * 1 * _) ⊗ₑ _) = _
    rw [h (t*1) (by rw [mul_one]; exact ⟨ht, htE⟩) _ (s.T_pos j)]
    rfl
  · intro j H a ha
    apply good_repeat a
    apply a.tens _ (a.const _)
    simp_rw [mul_right_comm t _ (s.T j)]
    exact ha _ _ (mul_nonneg ht (s.T_pos j).le)
  · intro ω
    exact d'.images ((rep z (q.pt ω) (t * q.τ ω)).tens (d'.ul.zero (.ofFinite Ξ)))
  · intro ω
    refine (d'.tight_map_iff (L.loc v) f' (x ω)).mp ?_
    let y : State D.G (.ofFinite Ω) := z.ray (D.chip _) (q.pt ω) (t * q.τ ω)
    calc
      _ = dist y 0 := ((ProbeAPI.straight ..).normal (D.cab Ω Ξ).solid
        (mul_nonneg ht (q.scale.nonneg ω))).tight
      _ = dist (x ω) 0 := by
        simpa only [zero_tens_zero] using!
          (dist_tens_tens_right y 0 (0 : State D.G (.ofFinite Ξ))).symm
  · intro ω
    exact (T.L v).act_refl _

end

public theorem plus [UltraResults] [ResizeFacts] [ProbeAPI] [FixedBayTheorem] :
    ParallelPlus where
  recorder := by
    intro _ _ _ _ _ _ _ _ _ _ L _ _ m rate _ f hd _ hρ
      _ _ _ _ v f' hsolar _ _ _ m' rate' chip
    obtain ⟨d⟩ := Site.exists_site ⟨_, f.pos⟩ ⟨_, hρ⟩ m rate
    obtain ⟨d'⟩ := Site.exists_site ⟨_, f.pos⟩ ⟨_, hρ⟩ m' rate'
    exact ⟨_, satellite L f hd f' hsolar d d' chip⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Transport
