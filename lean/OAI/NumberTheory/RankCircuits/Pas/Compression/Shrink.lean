/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Compression.Screen
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Land
public import OAI.NumberTheory.RankCircuits.Torque.Probe.Denominator

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth Square Compression HX
open Igneous Igneous.Freeze
set_option synthInstance.maxSize 4096

variable {z : Archive} (T : Torch z)

namespace Compression

variable {S : Obj.{0}} {m : ℕˢ}

lemma bit_orth_small (x : HP S (HFin (2*m))) :
    hpOrth (bit x) (smallAxis x) := by
  standardize
  exact (Port.coin_orth_half m).inside x

lemma free_bitShift (x : HP S (HFin (2*m))) :
    hpFree (smallAxis x) (bitShift x) := by
  have h := bit_orth_small x
  standardize with h
  exact h.symm.free.map (Port.coinShift m)

end Compression

namespace Deck
variable {p : HPrime} {X : z.main.H.Obj} (K : Deck z p X)
variable {m : ℕˢ}

lemma wind_inv {u} (hu : Cooled p u) :
    K.wind T u⁻¹ = (K.wind T u)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, (K.wind_comm T hu.inv hu).eq,← K.wind_mul T hu hu.inv,
    hu.mul_inv,K.wind_one]


/-- Residual conjugate of shift by `t`. -/
def fite (x : HP z.Spect (HFin m)) (t : Steps z) : X.Aut :=
  (K.gun T (fleckStep p (hpNode x + t)))⁻¹ *
    K.helm.shift x t * K.gun T (fleckStep p (hpNode x))


@[legal] theorem legal_fite : Legal (@fite z T) := by unfold fite; legal

open Obj.Iso in
lemma spin_flaw (x : HP z.Spect (HFin m)) {t} (ht : hpFree x t) :
    K.spin (flaw T p x t) = (K.fite T x t).hom - (K.helm.shift x t).hom := by
  have hr := T.rock_cooled K.test (fleckStep p (hpNode x + t))
  have a := cast_ok T p K.test hr.inv
  have b := z.hitch_ok p (hpShift x t)
  have c := cast_ok T p K.test (T.rock_cooled K.test (fleckStep p (hpNode x)))
  rw [flaw,K.spin_sub ((a.mul b).mul c) b,K.spin_mul (a.mul b) c,K.spin_mul a b,
    fite,hom_mul,hom_mul,K.covers.shift trivial trivial ht,K.seat_eq,
    gun_eq,K.gun_hom,← K.wind_inv T hr,K.wind_hom T hr.inv]
  rfl


/-- Defect through a half-motion (up to scalar denominator). -/
theorem fite_compress (x : HP z.Spect (HFin (2*m))) (t : ℤˢ)
    (e : ℕˢ) (he : K.depth e = 0) (h : p.nat * e ≤ m+1) :
    ∃ A B, K.helm.seat (denMatrix z.Spect (2*m)) *
        ((K.fite T x (iconst _ t)).hom - (K.helm.shift x (iconst _ t)).hom)
      = K.helm.seat A *
        ((K.fite T (smallAxis x) (bitShift x)).hom -
          (K.helm.shift (smallAxis x) (bitShift x)).hom) * K.helm.seat B := by
  obtain ⟨A,B,g⟩ := flaw_compress T p K.test x t e h
  refine ⟨A,B,?_⟩

  have a := z.hitch_ok p A
  have b := z.hitch_ok p B
  have d := z.hitch_ok p (denMatrix z.Spect (2*m))
  have f := flaw_ok T p K.test x (iconst _ t)
  have k := flaw_ok T p K.test (smallAxis x) (bitShift x)
  rw [seat_eq,seat_eq,seat_eq, ← K.spin_flaw T x (.const x t),
    ← K.spin_flaw T _ (free_bitShift x),← K.spin_mul d f,← K.spin_mul a k,← K.spin_mul (a.mul k) b]
  exact spin_clip he (d.mul f) ((a.mul k).mul b) g

end Deck


private lemma strand_den {S K : Type} [DecidableEq S] [Field K]
    (I : Type) (d : DecidableEq (S × I)) (m : ℕ) :
    letI := d
    strand I (icast K (Port.denMatrix S m)) =
      ((denom m).natAbs : K) • 1 := by
  let := d
  classical
  rw [Port.denMatrix_cast]
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [strand_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.one_apply]
  simp [denom]; split_ifs <;> simp_all

lemma hitch_denMatrix (z : Archive) (p : HPrime) (m : ℕˢ) :
    z.hitch p (denMatrix z.Spect m) = z.main.vertical p (z.main.natMat (mahDenom m)) := by
  unfold Archive.hitch
  congr 1
  standardize
  classical
  exact @strand_den _ _ inferInstance _ _ _ _

lemma logSize_vol (z : Archive) {m : ℕˢ} (hm : 0 < m) (hv : Vol m) :
    z.main.logSize m ≺ₐ[z.main.G.v] 1 := by
  have h1 : 1 ≤ (m : ℝˢ) := by standardize with hm; exact_mod_cast hm
  have h2 : (m : ℝˢ) ≤ pencilWidth^2 := by trop
  have h3 : 0 ≤ hlog m ∧ hlog m ≤ 2 * hlog pencilWidth := by
    standardize with h1 h2
    refine ⟨Real.log_nonneg h1,?_⟩
    simpa [Real.log_pow] using Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) h2
  unfold Params.logSize
  trop

lemma push_bij {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y : C.Obj}
    {f : X ⟶ₕ Y} {a : X.End} {b : Y.End} (h : a.Bijective)
    (hs : f.Surjective) (e : f.comp a = b.comp f) : b.Bijective := by
  refine Hom.Surjective.bijective ?_ le_rfl
  intro s y
  obtain ⟨v,rfl⟩ := hs y
  obtain ⟨u,rfl⟩ := h.2 v
  exact ⟨f u, by rw [← Hom.comp_apply,← e,Hom.comp_apply]⟩


variable {s : Slot} {p : HPrime} {r : Mode}

lemma vl_seat_den (d : Landing z s p r) (e : ℕˢ) {m : ℕˢ}
    (hm : 0 < m) (hv : Vol m) :
    ((d.vlDeck e).helm.seat (denMatrix z.Spect m)).Bijective := by
  apply push_bij _ (Obj.Sub.proj_surjective _) ((d.link_vl e).seat _)
  rw [Deck.seat_eq,hitch_denMatrix]
  exact z.main.mahY_bij d.slot d.prime d.mode.valid hm (logSize_vol z hm hv)

end OAI.NumberTheory.RankCircuits.Pas
