module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Dip
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Wash
import OAI.NumberTheory.Langlands.LatticeModifications.TipData.Mode.Dyad
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-!
# Dip compatibility at finite level

After killing the panel input, the actor transport law for divided
paint holds when
* hot inputs are pitched,
* the proposed dyes are associated with specified ratio, and
* the arrow level was at least `1 + n`.

The intended use is over a total-space/perfection ring with hot
parameters regular and allowing the regularity to be lost *after*
specialization.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle

open CategoryTheory AG JetRing
open Profile Exchange
open Gauge (matrix)

section
variable {p n : ℕ} [Fact p.Prime] {E C : Type}
  [CommRing C] [ZeroCast C p] [PerfectRing C p]
  {a : TipData n E} {m : a.Mode} {T : Tile p C} {l : ℕ∞}
  (pos : 0 < l)

local notation "τ" => WittVector.teichmuller p

private lemma cancel (good : T.Good) (le : (1:ℕ∞)+n ≤ l)
    {u v : C} (ht : T.t = u*v) {x : JetRing p l C} :
    m.pick (of T.γ) (of T.α) ∣ of (τ (m.dye T.t u v)) * x →
      residue pos (m.pick (of T.γ) (of T.α)) ∣ residue pos x := by
  intro d
  have d' : m.pick (of T.γ) (of T.α) ∣ of (τ T.t) ^ n * x := by
    rw [← map_pow,← map_pow]
    exact d.trans (mul_dvd_mul_right (map_dvd _ (map_dvd _ (m.dye_dvd ht))) x)
  have k : lower (le_self_add.trans le) (m.pick (of T.γ) (of T.α)) ∣
      lower (le_self_add.trans le) x := by

    cases m <;> rw [TipData.Mode.pick,lower_of]
    · exact cancel_pow_t good.twirl le d'
    · exact cancel_pow_t good le d'
    · exact cancel_pow_t good le d'
  have e := map_dvd (residue zero_lt_one) k
  rwa [residue_lower,residue_lower] at e

end

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A B : R.Alg} {q : S.inputs A} {q' : r.dst.inputs A}
  {i : R.I} {a : TipData R.n R.E} {l : ℕ∞}
  {x x' : S.atlas l A} {y y' : r.dst.atlas l A}
  {h : (r.tip i).info = some a} {m : a.Mode}
  {g : S.Actor l A} {j : r.dst.Actor l A}
  {p : 1 ≤ l} {t u v u' v' ρ : R.Coord A} {z z' : A}

local notation "τ" => WittVector.teichmuller R.p

private lemma bridge (eq : r.Matches q q') (hg : g.Fits q) (hj : j.Fits q')
    (riv : r.Rivets g j) (ex : hg.act x = x') (ey : hj.act y = y')
    (h : (r.tip i).info = some a) (m : a.Mode) :
    let γ := S.tags l q (r.left h)
    let α := S.tags l q (r.right h)
    let d := r.square h x y
    let d' := r.square h x' y'
    let k := m.leg h
    let G := ((g i).1 (.inl k)).1
    let H := ((j i).1 (.inl ((r.tip i).leg k))).1

    (∃ X, m.step.Across (m.pick γ α) (matrix G) X) ∧
    (∃ X, m.step.Across (m.pick γ α) (matrix H) X) ∧
    matrix (m.dst G H) * m.acrylic d γ α =
      m.acrylic d' γ α * matrix (m.src G H) := by
  have co := riv.coheres hg hj eq ex ey h
  have c := m.coerces_acrylic co
  dsimp only
  constructor
  · rw [panel_tag]
    have w : (S.profile i).step (.inl (m.leg h)) = m.step := m.word_leg h
    rw [← w]
    exact ⟨_,((Changes.Fit.actor hg i).edge (.inl (m.leg h))).across⟩
  constructor
  · rw [panel_tag]
    have w : (r.dst.profile i).step (.inl ((r.tip i).leg (m.leg h))) = m.step :=
      ((r.tip i).word_leg _).trans (m.word_leg _)
    have t := eq.tags l i (.inl (m.leg h))
    rw [← w, TipData.Mode.panel,t]
    exact ⟨_,((Changes.Fit.actor hj i).edge _).across⟩
  · cases m
    · rw [TipData.Mode.leg,TipData.Mode.pick,Tip.leg_fst]; exact c
    · rw [TipData.Mode.leg,TipData.Mode.pick,Tip.leg_snd]; exact c
    · rw [TipData.Mode.leg,TipData.Mode.pick,Tip.leg_snd]; exact c

private lemma kill (hp : r.Pitched h q t) (ht : t = u*v)
    (le : (1:ℕ∞)+R.n ≤ l) (p : 0 < l) {w : R.Jet l A}
    (hw : m.pick (S.tags l q (r.left h)) (S.tags l q (r.right h)) ∣
      of (τ (m.dye t u v)) * w) (f : A ⟶ B)
    (zero : f (core.proj R.p A (q (m.panel h))) = 0) :
    f (core.proj R.p A (residue p w)) = 0 := by
  obtain ⟨T,rfl,good,L,R'⟩ := hp.tile R.p
  have L' : of T.γ = S.tags l q (r.left h) := by rw [L]; rfl
  have R'' : of T.α = S.tags l q (r.right h) := by rw [R']; rfl
  rw [← L',← R''] at hw
  have k := map_dvd f.hom (map_dvd (core.proj R.p A).hom (cancel p good le ht hw))
  rw [L',R'',panel_tag,tags,Ground.tag,residue_of,← WittVector.constantCoeff_apply,
    map_sub,map_natCast,ZeroCast.eq_zero,WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero,zero_sub,map_neg,map_neg] at k
  change -(f (core.proj R.p A (q (m.panel h)))) ∣ _ at k
  rw [zero,neg_zero,zero_dvd_iff] at k
  exact k

/-- Character law for the divided comparison. Ratio convention:
the dye on the first chart (arrow source) equals ρ times that on
the second chart (target). -/
lemma Dip.compat (d : r.Dip h p m t u v q x y z)
    (d' : r.Dip h p m t u' v' q x' y' z')
    (hp : r.Pitched h q t) (ht' : t = u'*v')
    (ratio : m.dye t u v = ρ * m.dye t u' v')
    (le : (1:ℕ∞)+R.n ≤ l)
    (eq : r.Matches q q') (hg : g.Fits q) (hj : j.Fits q')
    (riv : r.Rivets g j) (ex : hg.act x = x') (ey : hj.act y = y')
    (f : A ⟶ B) (zero : f (core.proj R.p A (q (m.panel h))) = 0) :
    let tc := S.tone i (.inl (m.leg h)) m.e m.high (Actor.lower p g)
    let tc' := r.dst.tone i (.inl ((r.tip i).leg (m.leg h))) m.e m.high (Actor.lower p j)
    f (m.dst tc tc' * (core.proj R.p A ρ * z)) =
      f (z' * m.src tc tc') := by
  dsimp only
  obtain ⟨ag,aj,ac⟩ := bridge eq hg hj riv ex ey h m
  obtain ⟨w,k,rfl⟩ := d
  obtain ⟨w',k',rfl⟩ := d'
  have E := kill hp ht' le (zero_lt_one.trans_le p)
    (k.wash k' (r := of (τ ρ)) (by rw [ratio,map_mul,map_mul]) ag aj ac)
    f zero

  have W : (S.profile i).step (.inl (m.leg h)) = m.step := m.word_leg h
  have W' : (r.dst.profile i).step (.inl ((r.tip i).leg (m.leg h))) = m.step :=
    ((r.tip i).word_leg _).trans (m.word_leg _)
  rw [tone_lower,tone_lower,W,W']
  rw [map_sub,map_sub,show f _ = f.hom _ from rfl,map_sub,sub_eq_zero] at E
  simp only [map_mul,residue_of,WittVector.teichmuller_coeff_zero,
    m.map_src (residue (zero_lt_one.trans_le p)),m.map_dst (residue (zero_lt_one.trans_le p)),
    m.map_src (core.proj R.p A),m.map_dst (core.proj R.p A)] at E ⊢
  exact E

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
