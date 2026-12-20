/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Rod.Resonance

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
set_option synthInstance.maxSize 4096


namespace Assembly.Cab
variable [PlaceAPI] {z : Archive} {p : HPrime}
variable {X : z.main.H.Obj} (F : Cab z) (K : Deck z p X)


local notation "a" => traceP z.E p
local notation "P" => (p.nat:ℤˢ)
local notation "D" => (P - a + 1)

def hum (g : Gear) (j : ℤ) (i : Fin 12) (b : ℤˢ) : X.Aut :=
  F.ride K g j i (iconst _ b)

namespace Boiler
variable {F K} (B : Boiler F K)
local notation "Y" => B.steam

/-- A recurrence setting with speed bound on all tags
(or just positive tags for direct drive). -/
structure Pitch (g : Gear) (step : ℤ → ℝˢ) (θ C : ℝ) : Prop where
  cap : p.num ≼ₐ[pasFuel] 1
  phase : HasSt ((a:ℝˢ)/hsqrt p.num) (2 * Real.cos θ)
  pos j : 0 < step j
  rise j : step (j+1) = hsqrt p.num * step j
  range j : 1 / step j ≼ₐ[pasFuel] g.radius
  node j : volExtra * step j ≺ 1
  rate : 0 ≤ C
  speed (j) (hj : 0 < j ∨ g = .rollers) (b : ℤˢ) (hb : b * step j ≼ 1) :
    ((F.hum K g j 2 b • Y).nd Y).val ≤ₐ[2] std C * |b * step j|



namespace Pitch
variable {B} {g : Gear} {step : ℤ → ℝˢ} {θ C : ℝ} (h : B.Pitch g step θ C)
include h
local notation "M" => F.hum K g
variable {b : ℤˢ}

attribute [local trop_trigger hintCast] hintCast_hnatCast

lemma tiny (j) : step j ≺ 1 := by trop only [h.node j]

lemma fits {j} (hb : b * step j ≼ 1) : g.Fits b := by
  unfold Gear.Fits
  trop only [hb,h.pos j,h.range j]

lemma coeff : ((-a : ℤˢ):ℝˢ) ≼ p.num := by
  push_cast
  trop only [h.phase]

lemma capP : (P:ℝˢ) ≼ₐ[pasFuel] 1 := by push_cast; exact h.cap

lemma capA : ((-a : ℤˢ):ℝˢ) ≼ₐ[pasFuel] 1 := by trop only [h.coeff,h.cap]


lemma speed_all (j) (hj : 0 < j ∨ g = .rollers) (i)
    (hb : b * step j ≼ 1) :
    ((M j i b • Y).nd Y).val ≤ₐ[2] std C * |b * step j| := by
  have e : (M j i b • Y).nd Y =ₐ[2] (M j 2 b • Y).nd Y := by
    cases g
    · unfold hum; simp only [ride]; trop only
    · have r := retie_nd (K.retag_tuned F.torch (std j)) B.linen vol_volLong
        (F.axle i) (F.axle 2) (h.fits hb)
      unfold hum; simp only [ride]
      rtrop only [r]
  rtrop only [e,h.speed j hj b hb]


private lemma hum_tiny (j) (hj : 0 < j ∨ g = .rollers) (i)
    (hb : b * step j ≺ 1) : Mist 2 (M j i b • Y) Y := by
  rtrop only [hb,h.speed_all j hj i (b:=b) (by trop only [hb])]

private lemma note (j) (hj : 0 < j ∨ g = .rollers) {i} (hi : i < 8)
    {d : ℤˢ} (hd : (d:ℝˢ) ≼ p.num) :
    Mist 2 (F.ride K g j i (d • hpNode F.keys) • Y) Y := by
  apply B.ride_node g j hi (by trop only [hd,h.cap])
  intro n
  refine h.hum_tiny j hj i ?_
  push_cast
  have k : 0 ≤ (hval n:ℝˢ) ∧ (hval n:ℝˢ) < volExtra := by
    standardize; exact ⟨by positivity,by exact_mod_cast n.isLt⟩
  trop only [k,hd,h.rise j,h.rise (j+1),h.node (j+1+1)]


variable {i o r : Fin 12}

private lemma warm_trine (j) (hj : 0 < j ∨ g = .rollers) (v : Voices i o r)
    (hb : g.Fits b) : Mist 2 (F.trine K g j i o r (iconst _ b) • Y) Y := by
  refine B.extrap j h.capP h.capA v
    (h.note j hj v.hi (by push_cast; change p.num ≼ _; trop only))
    (h.note (j+1) (hj.imp (by omega) id) v.ho h.coeff)
    ?_ hb
  simpa only [one_smul] using h.note (j+2) (hj.imp (by omega) id) v.hr
    (d:=1) (by push_cast; trop only)

lemma fundamental (j) (v : Voices i o r) (hb : g.Fits b) :
    Mist 2 (M j i (P*b) • M (j+1) o (-a*b) • M (j+2) r b • Y) Y := by
  have c (d) : d • iconst z.Spect b = iconst _ (d*b) := by
    standardize; funext; simp
  unfold hum
  rw [← c, ← c, ← mul_smul, ← mul_smul]
  change Mist 2 (F.trine K g j i o r (iconst _ b) • Y) Y
  cases g with
  | rollers => exact h.warm_trine j (.inr rfl) v hb
  | direct =>
    rw [F.trine_direct,triple_tag _ K.test _ (std 1),← F.trine_direct K 1 i o r]
    exact h.warm_trine 1 (.inl (by decide)) v hb


lemma axis (j) {r r' : Fin 12} (hr : r < 8) (hr' : r' < 8) (hb : g.Fits b) :
    Mist 2 (M j r b • Y) (M j r' b • Y) := by
  obtain ⟨i,o,v,v'⟩ : ∃ i o, Voices i o r ∧ Voices i o r' := by
    let i : Fin 12 := if r ≠ 0 ∧ r' ≠ 0 then 0 else if r ≠ 1 ∧ r' ≠ 1 then 1 else 2
    let o : Fin 12 := if r ≠ 3 ∧ r' ≠ 3 then 3 else if r ≠ 4 ∧ r' ≠ 4 then 4 else 5
    have m : i < 3 ∧ i ≠ r ∧ i ≠ r' := by unfold i; split_ifs <;> omega
    have n : 3 ≤ o ∧ o < 8 ∧ o ≠ r ∧ o ≠ r' := by unfold o; split_ifs <;> omega
    exact ⟨i,o,
      ⟨by omega, n.2.1, hr, by omega, m.2.1,n.2.2.1⟩,
      ⟨by omega, n.2.1, hr',by omega, m.2.2,n.2.2.2⟩⟩
  obtain ⟨j,rfl⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
  exact Mist.unsmul _ (Mist.unsmul _
    ((h.fundamental j v hb).trans (h.fundamental j v' hb).symm))



end Pitch
section
variable {g : Gear} {i o : Fin 12} {b : ℤˢ}
local notation "M" => F.hum K g

lemma hum_comm {b c} (hi : i < 8) (ho : o < 8) {j j'} (e : j=j' ∨ i≠o)
    (hb : g.Fits b) (hc : g.Fits c) : Commute (M j i b) (M j' o c) :=
  (Ribbon.const hb).ride_comm K (.const hc) hi ho e

lemma hum_add {b c} (hi : i < 8) (j) (hb : g.Fits b) (hc : g.Fits c) :
    Mist 2 (M j i b • M j i c • Y) (M j i (b+c) • Y) := by
  unfold hum
  rw [← mul_smul, show iconst z.Spect (b+c) = iconst _ b + iconst _ c by standardize; rfl]
  exact B.ride_add (.const hb) (.const hc) j hi

lemma hum_neg (hi : i < 8) (j) (hb : g.Fits b) :
    Mist 2 (M j i b • M j i (-b) • Y) Y := by
  have u := B.hum_add hi j hb hb.neg
  unfold hum at u ⊢
  rwa [add_neg_cancel,
    show iconst z.Spect (0:ℤˢ) = 0 by standardize; rfl, ride_zero, one_smul] at u


end

omit [PlaceAPI] in
private lemma swap {s t : X.Aut} (e : Commute s t) (Z : X.Flag) :
    s • t • Z = t • s • Z := by rw [← mul_smul,e.eq,mul_smul]

namespace Pitch
variable {B} {g : Gear} {step : ℤ → ℝˢ} {θ C : ℝ} (h : B.Pitch g step θ C)
include h
local notation "M" => F.hum K g
variable {b : ℤˢ}


lemma relation (j) {i o r} (v : Voices i o r) (hb : g.Fits b) :
    Mist 2 (M j i (P*b) • Y) (M (j+1) o (a*b) • M (j+2) r (-b) • Y) := by
  have p₁ := hb.mul h.capP
  have p₂ := hb.mul h.capA
  rw [show a*b = -(-a*b) by ring]
  apply Mist.unsmul (M (j+2) r b)
  apply Mist.unsmul (M (j+1) o (-a*b))
  rw [swap (hum_comm v.hi v.hr (.inr v.ir) p₁ hb).symm,
      swap (hum_comm v.hi v.ho (.inr v.io) p₁ p₂).symm,
      swap (hum_comm v.ho v.hr (.inr v.opr) p₂.neg hb).symm]
  exact (h.fundamental j v hb).trans
    ((((B.hum_neg v.hr _ hb).smul _).smul _).trans (B.hum_neg v.ho _ p₂)).symm
