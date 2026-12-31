module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Reception
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Credit
import OAI.NumberTheory.Langlands.LatticeModifications.StencilForm.Bouquet
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.High
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.IncomeFunds

/-!
# Playing the fret

* `gap_split`: high-fee splitting gives gap additivity.
* `entries`: choose torches, and a virtual difference as a single object
  via a triangle. Avoids assembling compound stamps.
* `charge`: anthem wages are charges.
* `earns`: the wage evaluates the gap through scaled bare seer
  width, by relief credit; the moment identity extracts the leading
  coefficient, using the fee formula for the Euler polynomial.
* `haveReception`: Amber fret thus evaluates all income gaps.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open Lab Wall AG AG.Space
open Supply PIT Emission XP
open Filter _root_.CategoryTheory
open scoped Ac

namespace Reception

variable {R : Wall.Roster} {S : Wall.Shape R} {j : S.Flare}
  {A : Ordnance S} {F : Face} {d : Wall.Dial S F}
  {k : j.Seal A.D}
  {ν : A.D.Trace} {σ : ℝ} {N : Set A.D.Stone}
  [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  {admitTorch : Set A.D.Stone → Narrow x → Prop}
  {c : Seal.Mode}
  {p : (A.alcove d).Bounty (x.venue U c F m)}
  (h : Reception j k ν σ N a b s admitTorch p)
  {w : (x.scene U F m).seed.Obj}
  {M : Set A.D.Stone} (hM : guest N M) {t : Narrow x} (ok : admitTorch M t)
  {y : ℚ}

include h hM ok

private lemma backedPaint (hy : 0 ≤ y) : BackedPaint U b s F m (brow t m y) :=
  ⟨_,_,_,hy,h.backed hM ok,rfl⟩

lemma gap_split [WhAPI] [BureauAPI]
    {L} (hL : guest N L)
    (disj : Disjoint M L)
    {u v} (hu : admitTorch L u) (hv : admitTorch (M ∪ L) v)
    (hy : 0 ≤ y)
    (hun : guest N (M ∪ L))
    (w : (x.scene U F m).seed.Obj)
    {g} (hg : IsCharge (G := ℂ) (C := (x.venue U c F m).C.triCat) g) :
    gap x U b s c F m w (brow v m y) g =
      gap x U b s c F m w (brow t m y) g + gap x U b s c F m w (brow u m y) g := by
  have r := (h.backed hM ok).choose_spec
  have e := (upper_live r.age.nonempty r.lit.pos hy).mono fun _ l =>
    h.split hM hL disj ok hu hv _ y l
  exact gap_disjoint hg h.mode w (backedPaint h hun hv hy)
    (backedPaint h hM ok hy) (backedPaint h hL hu hy)
    ⟨e.mono fun _ k => k.le_inf,e.mono fun _ k => k.inf_le⟩
    (e.mono fun _ k => k.sup)

omit hM ok

lemma entries (h₀ : admitTorch N t) (w : (x.scene U F m).seed.Obj) (y : ℚ) :
    ∃ (e : Set A.D.Stone → Narrow x)
        (Z : Set A.D.Stone → (x.venue U c F m).C.Obj),
      e N = t ∧ (∀ M, guest N M → admitTorch M (e M)) ∧
      ∀ (M) {g}, IsCharge (C := (x.venue U c F m).C.triCat) g →
        g (Z M) = gap x U b s c F m w (brow (e M) m y) g := by
  classical
  have per (M) : ∃ t', (M = N → t' = t) ∧ (guest N M → admitTorch M t') := by
    by_cases hMN : M = N
    · subst M
      exact ⟨t,fun _ => rfl,fun _ => h₀⟩
    by_cases aM : guest N M
    · obtain ⟨_,ht⟩ := h.find aM
      exact ⟨_,fun b => (hMN b).elim,fun _ => ht⟩
    · exact ⟨t,fun _ => rfl,fun b => (aM b).elim⟩
  choose e he good using per
  let q M := mold U b s c F m w (brow (e M) m y)
  let r := ((x.scene U F m).gen c).obj w
  choose Z f hz using fun M => (x.venue U c F m).C.triCat.fiber (0 : q M ⟶ r)
  refine ⟨e,Z,he _ rfl,good, ?_⟩
  intro M g hg
  change _ = g (q M) - g r
  exact eq_sub_of_add_eq (hg ⟨_,_,hz M⟩).symm

variable (p) in
abbrev wage {i : ℕ} (s : A.Anthem d F.cone.unit i) (Z : (x.venue U c F m).C.Obj) :=
  s.inspect (p.stamp Z)

theorem charge (e : A.Anthem d F.cone.unit j.m) :
    IsCharge (C := (x.venue U c F m).C.triCat) (wage p e) :=
  h.pays.choose_spec.isCharge (e.valid 1).active (e.valid 1).eligible

variable [AnnualAPI] (hw : Ordinary w)
  {z B} {f : B ⟶ ((x.scene U F m).gen c).obj w}
  (hf : Wh t U F a m c z w y f)

include hM ok hw hf

private theorem cost (q) :
    MvPolynomial.eval (rc q) (duelist w B) =
      -(σ * ν.amount M : ℂ) * j.form.R (d.width (qr (F.pack w.1.val.width)) + d.width q) y := by
  let L := d.width.prod (0 : (F → ℝ) →ₗ[ℝ] ℝ)
  let e := (d.width (qr (F.pack w.1.val.width)), (y : ℝ))
  have glue q : e + L q = (e.1 + d.width q, (y:ℝ)) :=
    Prod.ext rfl (add_zero _)
  change _ = _ * (j.form.vol (e.1 + d.width q, (y:ℝ)) : ℂ)
  rw [← glue]
  apply j.form.vol_extension
  obtain ⟨_,_,ht,g⟩ := h.lit hM ok
  have hb := h.backed hM ok
  have a := hb.choose_spec
  have pos : 0 ≤ y := hf.choose
  have ev := (enter_upper (F := F) w.1.property.width.supports).eventually
    (upper_live a.age.nonempty a.lit.pos pos)
  filter_upwards [ev] with v hv
  rw [AnnualAPI.eval hb ht hw hf v hv,g _ _ hv,glue]
  unfold rateCard
  rw [map_add,F.pack_extend, map_add,map_add]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, neg_mul]
  rfl

omit hf
variable [WhAPI] [BureauAPI] [Service] [BookLaw] [SealLaw]

theorem earns (hy : 0 ≤ y) (res : Resonant j d)
    (l) (hl : d.Lifts l) (e : A.Anthem d F.cone.unit j.m) (r : ℚ)
    (hp : ∀ n, j.Prices k n M (e.award n).X (e.award n).fee)
    (hwins : ∀ n, (e.award n).Report j.seer l False r) :
    gap x U b s c F m w (brow t m y) (wage p e) =
      (ribbon j σ y : ℂ) * j.scale * ν.amount M * r := by
  obtain ⟨z,_,cr⟩ := h.safe hM ok l hl e r hp hwins
  have hb := h.backed hM ok
  obtain ⟨B,_,hf⟩ := WhAPI.exists_record hb h.mode z w y hy
  have hpay := hf.none hb cr
  let q := ((x.scene U F m).gen c).obj w
  let read := j.seer.width l
  let χ := (x.venue U c F m).P.χ
  change wage p e B - r * read (χ B) = wage p e q - r * read (χ q) at hpay
  calc
    _ = wage p e B - wage p e q := (hf.carve hb).gap_eq (h.charge e)
    _ = (r:ℂ) * read (χ B - χ q) := by rw [map_sub,mul_sub]; linear_combination hpay
    _ = _ := by
      change _ * j.seer.width l (duelist w B) = _
      rw [res l hl _ _ _ _ (cost h hM ok hw hf)]
      unfold ribbon
      push_cast
      ring

end Reception

variable [Service] [WhAPI] [BureauAPI] [AnnualAPI] [BookLaw] [SealLaw]

public theorem haveReception : ReceptionAPI where
  trace {R S j A F d k ν σ N} _ {I K} _ {T x U a m b s admitTorch c p}
      _ _ _ _ _ _ _ _
      amb res h bal {e} he state {t} mem {w} ord {y} hy α := by
    obtain ⟨u, Z, rfl, du, read⟩ := h.entries mem w y
    obtain ⟨l,hl⟩ := h.lift
    obtain ⟨_,pay⟩ := h.pays
    have staff := ((h.backed ⟨h.coin, Set.Subset.rfl⟩ mem).valid c c).staffed
    rw [← read N (pay.income_isCharge state α staff)]
    apply amb.fret A d k h.usable h.epoch.some h.dial l hl F.cone.unit F.cone.unit_pos
      ν bal N (fun M => p.stamp (Z M)) (ribbon j σ y) _ e he α
    constructor
    · exact h.coin
    · intro M _ _
      exact pay.trusted _ staff
    · intro M L hM hL sub disj e
      change Reception.wage p e (Z _) = Reception.wage p e _ + Reception.wage p e _
      have c := h.charge e
      rw [read _ c, read M c, read L c]
      have m : guest N M := ⟨hM,(Set.union_subset_iff.mp sub).1⟩
      have n : guest N L := ⟨hL,(Set.union_subset_iff.mp sub).2⟩
      have z : guest N (M ∪ L) :=
        ⟨⟨hM.clopen.union hL.clopen,fun g hg => by
          rw [Set.preimage_union, hM.fixed g hg, hL.fixed g hg]⟩,sub⟩
      exact h.gap_split m (du _ m) n disj (du _ n) (du _ z) hy z w c
    · intro M hM sub e r hp hw
      change Reception.wage p e (Z _) = _
      have m : guest N M := ⟨hM,sub⟩
      rw [read _ (h.charge e), ← ν.amount_eq hM.clopen]
      exact h.earns m (du _ m) ord hy res l hl e r hp (fun n => ⟨hw n, False.elim⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
