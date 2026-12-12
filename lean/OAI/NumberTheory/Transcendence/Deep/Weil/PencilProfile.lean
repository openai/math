module

public import OAI.NumberTheory.Transcendence.Deep.Weil.PointCount
public import OAI.NumberTheory.Transcendence.Deep.Weil.SquareCount
public import OAI.NumberTheory.Transcendence.Deep.Weil.Simultaneous
import OAI.NumberTheory.Transcendence.Deep.Weil.TraceSetup
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-!
# Cohomological verification of the pencil input

For sufficiently compatible powers of Frobenius, compute profiles of the
various smooth projective schemes in the pencil diagram. Combine:

* MV sandwich from two excision squares, using the cohomological weight
  operator (no Frobenius action needed on singular terms);
* trace and the second moment (variance) point count inequality;
* hard and weak Lefschetz.

This gives the pencil certificate, hence purity for framed actions.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter

namespace OAI.NumberTheory.Transcendence.Deep.Weil.Theory

open SpecCycle
open Profile hiding count

variable {S : Setting} (T : Theory S)
variable {X Y : SchFT S.O} [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]
  {d n : ℕ}

section

variable [TraceFormula] {f : SpecEnd X}

lemma coord_counts (hn : 0 < n) (hx : Dim X d) (hf : Coordinate n f) (r : ℕ) (hr : 0 < r) :
    Profile.count (S.p^n) r (Coh.profile (S.p^n) (T.sp f)) = count (f^r) := by
  rw [T.count_profile, TraceFormula.trace T hx ((hf.pow r).traceable (Nat.mul_pos hn hr))]

/-! ## Projective action and HL -/

omit [TraceFormula] in
lemma dimLine : Dim (S.space (Fin 2)) 1 := S.dim_P 1

omit [TraceFormula] in
lemma prankLine : (T.H (S.space (Fin 2))).PRank 1 := T.rankP 1

lemma fixesLine (hn : 0 < n) :
    Coh.FixesTwo (S.p^n) (T.sp (PEnd S (Fin 2) n)) := by
  obtain ⟨_,L⟩ := T.lclass dimLine
  apply T.prankLine.fixesTwo_line L (zero_lt_one.trans (S.one_lt hn))
  rw [TraceFormula.trace T dimLine (framedP.coordinate.traceable hn), count_line S hn,
    Nat.cast_add,Nat.cast_one]

lemma fixesP (ι : Type) [Finite ι] (hn : 0 < n) :
    Coh.FixesTwo (S.p^n) (T.sp (PEnd S ι n)) := by
  rcases le_or_gt (Nat.card ι) 1 with h|h
  · exact (T.prank ι).fixesTwo_low (by omega) _ _
  · obtain ⟨j,_,hj⟩ := exists_line S n h
    obtain ⟨_,L⟩ := T.hl dimLine j
    exact (T.prank ι).fixesTwo_of_line (by omega) T.prankLine (T.compatible hj)
      L (T.fixesLine hn)

lemma hl_framed (hn : 0 < n) (hx : Dim X d) (hf : Framed n f) :
    HL d (Coh.profile (S.p^n) (T.sp f)) := by
  obtain ⟨ι,_,j,_,hj⟩ := hf.comm
  obtain ⟨z,L⟩ := T.hl hx j
  apply L.profile_hl
  rw [← ((T.compatible hj).norm _).comm,T.fixesP ι hn]

lemma profileP (ι : Type) [Finite ι] (hn : 0 < n)
    (e : Nat.card ι = d+1) (hd : 0 < d) :
    IsProj d (Coh.profile (S.p^n) (T.sp (PEnd S ι n))) := by
  have p := T.prank ι
  rw [show (Nat.card ι:ℤ)-1 = d by omega] at p
  have dim : Dim (S.space ι) d := by
    rw [show d = Nat.card ι - 1 by omega]; exact dim_rel _
  obtain ⟨_,L⟩ := T.lclass dim
  exact p.isProj hd L (T.fixesP ι hn)

lemma profileLine (hn : 0 < n) :
    Coh.profile (S.p^n) (T.sp (PEnd S (Fin 2) n)) = lineClass :=
  (T.profileP (d := 1) _ hn (Nat.card_fin _) zero_lt_one).unique isProj_lineClass

end

/-! ## Synchronized profiles -/

def packet (m : ℕ) (X : SchFT S.O) [Smooth X.π] [IsProjective X.π] : Profile :=
  Coh.profile (S.p^m.factorial) (T.sp (syn X m))

lemma packet_compat (u : X ⟶ Y) :
    ∀ᶠ m in atTop, Coh.Compatible (T.sp (syn Y m)) (T.sp (syn X m)) (T.pull u) :=
  (syn_nat _).mono fun _ h => T.compatible h

lemma packet_mul (X Y : SchFT S.O) [Smooth X.π] [IsProjective X.π]
    [Smooth Y.π] [IsProjective Y.π] :
    ∀ᶠ m in atTop, T.packet m (X.prod Y) = T.packet m X * T.packet m Y := by
  filter_upwards [T.packet_compat (X.fst Y),T.packet_compat (X.snd Y)]
  exact fun _ h g => (T.product X Y).profile_mul h g _

lemma packet_wl (hx : Dim X d) {u : Y ⟶ X} (hu : SFT.AffineCut u) :
    ∀ᶠ m in atTop,
      (∀ i, i < (d:ℤ) → pc i (T.packet m X) ≤ pc i (T.packet m Y)) ∧
      (∀ i, i+1 < (d:ℤ) → pc i (T.packet m X) = pc i (T.packet m Y)) := by
  filter_upwards [T.packet_compat u] with m h
  exact ⟨fun i hi => h.le ((T.wl hx hu).inj i hi) _,
    fun i hi => h.eq ((T.wl hx hu).bij i hi) _⟩

lemma packet_split (h : Pencil.SplitPoints X) :
    ∃ k : ℕ, ∀ᶠ m in atTop, T.packet m X = k := by
  obtain ⟨ι,_,s,hs⟩ := h
  let := Fintype.ofFinite ι
  have part : Partition s := by
    intro K _ t
    let e : (Σ _ : ι, S.bot.pt t) ≃ ι :=
      { toFun := Sigma.fst
        invFun := fun i => ⟨i, SFT.basePt t⟩
        left_inv := by rintro ⟨i,x⟩; cases Subsingleton.elim x (SFT.basePt t); rfl
        right_inv := fun _ => rfl }
    exact (Function.Bijective.of_comp_iff _ e.symm.bijective).mp (hs K t)
  refine ⟨Fintype.card ι, ?_⟩
  filter_upwards [eventually_all.mpr (fun i => T.packet_compat (s i))] with m hm
  have he : syn S.bot m = 𝟙 _ := spec_ext fun _ => Subsingleton.elim _ _
  rw [packet,(T.union part).profile_sum hm]
  simp [he,T.sp_id,T.point.profile_id]

lemma packet_compat₂ {U : SchFT S.O} (f : X ⟶ U) (g : U ⟶ Y) :
    ∀ᶠ m in atTop, Coh.Compatible (T.sp (syn Y m)) (T.sp (syn X m)) (T.pull g ≫ T.pull f) :=
  by rw [← T.pull_comp]; exact T.packet_compat _

lemma packet_hl [TraceFormula] (hx : Dim X d) :
    ∀ᶠ m in atTop, HL d (T.packet m X) :=
  (syn_framed X).mono fun m => T.hl_framed m.factorial_pos hx

lemma packetLine [TraceFormula] :
    ∀ᶠ m in atTop, T.packet m (S.space (Fin 2)) = lineClass := by
  filter_upwards [syn_P S (Fin 2)] with m h
  rw [packet,h,T.profileLine m.factorial_pos]

lemma packet_count [TraceFormula] (hx : Dim X d) :
    ∀ᶠ m in atTop, ∀ r > 0,
      Profile.count (S.p^m.factorial) r (T.packet m X) = count (syn X m ^ r) :=
  (syn_framed X).mono fun m h => T.coord_counts m.factorial_pos hx h.coordinate

/-! ## Square counts -/

private lemma syn_fin (A : SchFT S.O) [IsProjective A.π] :
    ∀ᶠ m in atTop, ∀ r > 0, Finite (Fixed (syn A m ^ r)) :=
  (syn_framed A).mono fun m h r hr =>
    ((h.coordinate.pow r).traceable (Nat.mul_pos m.factorial_pos hr)).finite

private lemma syn_comm {A B : SchFT S.O} [IsProjective A.π] [IsProjective B.π]
    (u : A ⟶ B) :
    ∀ᶠ m in atTop, CommF (syn A m) (syn B m) u := syn_nat _

private lemma syn_exc {A B C D : SchFT S.O}
    [IsProjective A.π] [IsProjective B.π] [IsProjective C.π] [IsProjective D.π]
    {u : A ⟶ B} {v : A ⟶ C} {p : B ⟶ D} {q : C ⟶ D}
    (pb : IsPullback u.hom v.hom p.hom q.hom)
    (exc : IsProperExcision p.hom q.hom) :
    ∀ᶠ m in atTop, ∀ r > 0,
      count (syn D m ^ r) + count (syn A m ^ r) =
      count (syn B m ^ r) + count (syn C m ^ r) := by
  filter_upwards [syn_fin A,syn_fin B,syn_fin C,syn_fin D,
    syn_comm u,syn_comm v,syn_comm p,syn_comm q] with m ha hb hc hd hu hv hp hq r hr
  have := ha r hr
  have := hb r hr
  have := hc r hr
  have := hd r hr
  exact CommF.excision pb exc (hu.pow _) (hv.pow _) (hp.pow _) (hq.pow _)

private lemma syn_cauchy {A B D : SchFT S.O}
    [IsProjective A.π] [IsProjective B.π] [IsProjective D.π]
    {u w : A ⟶ B} {p : B ⟶ D} (pb : IsPullback u.hom w.hom p.hom p.hom) :
    ∀ᶠ m in atTop, ∀ r > 0,
      count (syn B m ^ r)^2 ≤ count (syn D m ^ r) * count (syn A m ^ r) := by
  filter_upwards [syn_fin A,syn_fin B,syn_fin D, syn_comm u,syn_comm w,syn_comm p]
    with m ha hb hd hu hw hp r hr
  have := ha r hr
  have := hb r hr
  have := hd r hr
  exact CommF.cauchy pb (hu.pow _) (hw.pow _) (hp.pow _)

/-! ## Applying a pencil -/

local notation "L" => S.space (Fin 2)
local notation "P" => S.space (Pencil.Coord d)

section

variable (G : Pencil.Setup X d)

omit [Smooth X.π] [IsProjective X.π]

variable [TraceFormula]

private lemma variance :
    ∀ᶠ m in atTop, ∀ r > 0, ∃ a : ℕ,
      Profile.count (S.p^m.factorial) r
        (lineClass * (T.packet m G.W - T.packet m G.N * (T.packet m G.Q - 1))
          - T.packet m G.Y ^ 2) = a := by
  have dimNQ := Dim.prod G.dimN G.dimQ
  filter_upwards [T.packet_mul G.N G.Q,T.packetLine,
    T.packet_count dimLine,T.packet_count G.dimY,
    T.packet_count G.dimN,T.packet_count G.dimW,T.packet_count dimNQ,
    syn_exc G.res_pb G.res_exc,syn_cauchy G.product] with m hm hl cl cy cn cw cnq exc cauch r hr
  rw [mul_sub (T.packet m G.N),mul_one, ← hm, ← hl,
    map_sub, map_mul, map_sub, map_sub, map_pow, cl r hr,cy r hr,cw r hr,cn r hr,cnq r hr]
  have e := congrArg (fun a : ℕ => (a:ℂ)) (exc r hr)
  simp only [Nat.cast_add] at e
  have ew : (count (syn G.W m ^ r) : ℂ) - (count (syn (G.N.prod G.Q) m ^ r)
      - (count (syn G.N m ^ r) : ℂ)) = count (syn G.Z m ^ r) := by
    rw [sub_sub_eq_add_sub, add_comm, ← e, add_sub_cancel_right]
  rw [ew, ← Nat.cast_mul, ← Nat.cast_pow, ← Nat.cast_sub (cauch r hr)]
  exact ⟨_,rfl⟩

omit [TraceFormula] in
private lemma dimP : Dim P (Pencil.z d) := by
  simpa only [Quad.card_index] using dim_rel (T := Sp S.O) (Pencil.Coord d)

private lemma quad :
    ∀ᶠ m in atTop, ∀ r > 0,
      ((S.p^m.factorial:ℕ):ℂ)^r * Profile.count (S.p^m.factorial) r (T.packet m G.Q)
        - Profile.count (S.p^m.factorial) r (T.packet m P)
        + 1 = (((S.p^m.factorial:ℕ):ℂ)^r)^d := by
  filter_upwards [syn_comm G.iQ,syn_P S (Pencil.Coord d),
    T.packet_count G.dimQ, T.packet_count (dimP (d := d))] with m comm hp cq cp r hr
  have := G.cutQ.closed
  have hc := comm.pow r
  rw [hp,powP] at hc
  rw [sub_add_eq_add_sub, sub_eq_iff_eq_add', cq r hr, cp r hr, hp,powP]
  exact_mod_cast (show (S.p ^ m.factorial)^r * count (syn G.Q m ^ r) + 1 =
      count (PEnd S (Pencil.Coord d) (m.factorial*r)) + ((S.p^m.factorial)^r)^d from by
    rw [← pow_mul]
    exact Quad.count_eq G.iQ (Nat.mul_pos m.factorial_pos hr) G.equation hc)

private lemma proj (hd : 3 ≤ d) :
    ∀ᶠ m in atTop, IsProj (2*(d:ℤ)-1) (T.packet m P) := by
  filter_upwards [syn_P S (Pencil.Coord d)] with m hm
  rw [packet,hm,show 2*(d:ℤ)-1 = ((2*d-1:ℕ):ℤ) by omega]
  exact T.profileP _ m.factorial_pos (by rw [Quad.card_index]; omega) (by omega)

end

section

variable [TraceFormula] (G : Pencil.Setup X d)

private lemma sandwich (hx : Dim X d) :
    ∀ᶠ m in atTop, ∀ i : ℤ, i ≤ 2*(d:ℤ)-1 →
      pc i (arms (T.packet m X) (T.packet m G.Y)) ≤ pc i (T.packet m G.W + T.packet m G.N) ∧
      (i < 2*(d:ℤ)-1 →
        pc i (T.packet m G.W + T.packet m G.N) - pc i (arms (T.packet m X) (T.packet m G.Y)) ≤
        pc i (T.packet m G.N * T.packet m G.Q)) := by
  filter_upwards [T.packet_compat₂ G.u₁ G.iU,T.packet_compat₂ G.u₂ G.iU,
    T.packet_compat₂ G.n G.l₁,T.packet_compat₂ G.r G.l₁,
    T.packet_compat₂ G.n G.l₂,T.packet_compat₂ G.r G.l₂,
    T.packet_compat (G.N.fst G.Q),T.packet_compat G.e,
    T.packet_mul G.Y X,T.packet_mul X L,T.packet_mul (X.prod L) X,T.packet_mul G.N G.Q,
    T.packetLine] with m ht₁ ht₂ hn₁ hr₁ hn₂ hr₂ hn he y x xx q l i hi
  rw [arms, ← y, ← l, ← x, ← xx, ← q, add_comm (T.packet m G.W)]
  have w := T.wl ((hx.prod dimLine).prod hx) G.cutU
  obtain ⟨lower,upper⟩ := (T.mv G.union_pb G.union_exc).sandwich (S.p^m.factorial)
    (T.mv G.res_pb G.res_exc) (T.respects G.iU)
    (T.wt _) (T.wt _) (T.wt _) (T.wt _) (T.wt _) (T.wt _)
    ht₁ ht₂ hn₁ hr₁ hn₂ hr₂ hn he i (w.bij _ (by omega))
  exact ⟨lower, fun h => upper (w.surj _ (by omega))⟩

lemma pencil_input (hd : 3 ≤ d) (hx : Dim X d) :
    ∀ᶠ m in atTop, ∃ k, Profile.PencilInput (S.p^m.factorial) d k
      (T.packet m X) (T.packet m G.Y) (T.packet m G.W) (T.packet m G.Q) (T.packet m P) := by
  obtain ⟨k,hk⟩ := T.packet_split G.split
  filter_upwards [T.packet_hl hx,T.packet_hl G.dimY,T.packet_hl G.dimW,T.packet_hl G.dimQ,
    T.proj hd,T.packet_wl dimP G.cutQ,T.packet_wl (hx.prod dimLine) G.cutY,
    T.sandwich G hx,T.variance G,T.quad G,
    T.packet_mul X L,T.packetLine,hk]
    with m x y w q p cutQ cutY sand var qcount xl l ek
  rw [xl,l] at cutY
  rw [ek] at sand var
  exact ⟨k, {
    hl := x
    yPal := y.pal
    wPal := by rw [show 2*(d:ℤ)-1 = (Pencil.z d:ℤ) by unfold Pencil.z; omega]; exact w.pal
    qPal := by
      rw [show 2*(d:ℤ)-2 = ((Pencil.z d - 1 : ℕ):ℤ) by unfold Pencil.z; omega]
      exact q.pal
    proj := p
    quadWL i hi := (cutQ.2 i (by unfold Pencil.z; omega)).symm
    yWL i hi := cutY.2 i (by omega)
    yMid := cutY.1 d (by omega)
    lower i hi := (sand i hi).1
    upper i hi := (sand i hi.le).2 hi
    variance := var
    quadCount := qcount }⟩

end

variable [TraceFormula]

lemma has_pencil [Pencil.Geometry] {f : SpecEnd X}
    (hd : 3 ≤ d) (hx : Dim X d) (hf : Coordinate n f) (hn : 0 < n) :
    HasPencil (S.p^n) d (Coh.profile (S.p^n) (T.sp f)) := by
  obtain ⟨G⟩ := Pencil.Geometry.exists_setup S.σ S.surj S.two X d hd hx
  obtain ⟨m,⟨k,h⟩,r,hr,e,e'⟩ := ((T.pencil_input G hd hx).and (hf.syn_pow hn)).exists
  rw [e,pow_mul] at h
  refine ⟨r,hr,_,_,_,_,_,k,fun i => ?_,h⟩
  rw [packet,e,e',pow_mul,T.sp_pow]
  exact Coh.pc_pow (zero_lt_one.trans (S.one_lt hn)) _ _ _

def Good (n d : ℕ) (Pfl : Profile) : Prop :=
  ∃ (X : SchFT S.O) (_ : Smooth X.π) (_ : IsProjective X.π) (_ : Dim X d)
    (f : SpecEnd X) (_ : Framed n f), Coh.profile (S.p^n) (T.sp f) = Pfl

lemma family (hn : 0 < n) : HLFamily (T.Good n) where
  line := ⟨_,inferInstance,inferInstance,dimLine,_,framedP,T.profileLine hn⟩
  mul := by
    rintro d e _ _ ⟨X,_,_,hx,f,hf,rfl⟩ ⟨Y,_,_,hy,g,hg,rfl⟩
    exact ⟨_,inferInstance,inferInstance,hx.prod hy,_,hf.prod hg,T.profile_prod _ f g⟩
  hl := by
    rintro d _ ⟨X,_,_,hx,f,hf,rfl⟩
    exact T.hl_framed hn hx hf

variable [Pencil.Geometry]

lemma framed_pure (hn : 0 < n) {f : SpecEnd X} (hx : Dim X d) (hf : Framed n f)
    (h0 : Function.Injective ((T.sp f).app 0)) :
    Coh.Pure (S.p^n) (T.sp f) := by
  have hq := S.one_lt hn
  refine Coh.pure_of_small hq (T.pd hx) (T.hl_framed hn hx hf).pal
    ((T.family hn).small (d := d) (zero_lt_one.trans hq) 3 ?_
      ⟨X,inferInstance,inferInstance,hx,f,hf,rfl⟩)
    h0 (fun r hr => ⟨_,T.coord_counts hn hx hf.coordinate r hr⟩)
  rintro e he _ ⟨Y,_,_,hy,g,hg,rfl⟩
  exact T.has_pencil he hy hg.coordinate hn

omit [TraceFormula] [Pencil.Geometry] in
private lemma pure_norm {A : Coh} {f : A ⟶ A} {q : ℕ} (hq : 0 < q)
    (h : Coh.Pure q f) (σ : ℂ ≃ₐ[ℚ] ℂ) (i : ℤ) (a : ℂ)
    (ha : eAtom a ≤ pc i (Coh.profile q f)) :
    ‖σ a‖ = 1 := by
  have hb : eAtom (amp q i * a) ≤ specCycle (f.app i) := by
    rw [← Coh.pc_unnormalize q, map_mul]
    exact mul_le_mul_of_nonneg_left ha (eAtom_nonneg _)
  have e := coeff_mapAtoms σ.injective (specCycle (f.app i)) (amp q i * a)
  rw [(h i).invariant] at e
  have he := (h i).norm_sq _ (by rw [e]; exact (eAtom_le (specCycle_nonneg _)).mp hb)
  rw [map_mul,norm_mul,mul_pow, ← norm_pow, ← map_pow, amp_sq hq, map_zpow₀,
    map_natCast,norm_zpow,Complex.norm_natCast] at he
  have hp : (q:ℝ) ^ i ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hq.ne')
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one (show (2:ℕ) ≠ 0 by decide), one_pow]
  exact mul_left_cancel₀ hp (he.trans (mul_one _).symm)

theorem coordinate_pure (hn : 0 < n) {f : SpecEnd X}
    (hx : Dim X d) (hf : Coordinate n f)
    (h0 : Function.Injective ((T.sp f).app 0)) :
    Coh.Pure (S.p^n) (T.sp f) := by
  have hq := S.one_lt hn
  have hq' := zero_lt_one.trans hq
  obtain ⟨r,hr,h⟩ := hf.exists_framed hn
  have hp := T.framed_pure (Nat.mul_pos hn hr) hx h (by
    rw [T.sp_pow,Coh.pow_app,Module.End.coe_pow]
    exact h0.iterate r)
  rw [T.sp_pow,pow_mul] at hp
  intro i
  rw [← Coh.pc_unnormalize (S.p^n)]
  refine Profile.pureCycle hq (fun m hm => ⟨_,T.coord_counts hn hx hf m hm⟩)
    ?_ (Coh.pc_nonneg _ _) i
  intro σ j a ha
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one hr.ne', one_pow, ← norm_pow, ← map_pow]
  apply pure_norm (pow_pos hq' r) hp σ j
  rw [Coh.pc_pow hq', ← powAtoms_eAtom]
  exact powAtoms_mono r ha

end OAI.NumberTheory.Transcendence.Deep.Weil.Theory

namespace OAI.NumberTheory.Transcendence.Deep.Weil

/-! ## Removing the dimension hypothesis -/

variable {S : Setting} {X : SchFT S.O} [Smooth X.π]

lemma FrobForm.rdim {n : ℕ} {f : SpecEnd X} (hf : FrobForm f n) (x : Pts X) :
    X.π.rdim (act f x).val.support = X.π.rdim x.val.support := by
  obtain ⟨B,u,Y,_,_,c,hp,h⟩ := hf
  have e (y : (special X).ratPt) :
      X.π.rdim (specPts X y).val.support = Y.π.rdim (c.hom y.val.support) :=
    (Scheme.Hom.rdim_baseChange (specCart X).pb y.val.support).symm.trans
      (Scheme.Hom.rdim_baseChange c.pb y.val.support)
  obtain ⟨x,rfl⟩ := (specPts X).surjective x
  rw [act_specPts,e,e,SFT.pt_val,Scheme.pt.support_pt, ← Scheme.Hom.comp_apply,
    h, Scheme.Hom.comp_apply,Scheme.iterateFrobenius_apply]

namespace Theory

variable [IsProjective X.π]

private lemma exists_piece (d : ℕ) :
    ∃ (A : SchFT S.O) (_ : Smooth A.π) (_ : IsProjective A.π)
      (_ : Dim A d) (u : A ⟶ X) (_ : IsClosedImmersion u.hom),
        ∀ x, x ∈ Set.range u.hom ↔ X.π.rdim x = d := by
  let U : X.X.Opens :=
    ⟨_, X.π.isLocallyConstant_rdim.isOpen_fiber d⟩
  have : IsClosedImmersion U.ι := .of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]
    exact X.π.isLocallyConstant_rdim.isClosed_fiber d)
  have : IsSFT (U.ι ≫ X.π) := {}
  have hsm : Smooth (U.ι ≫ X.π) := inferInstance
  refine ⟨⟨_, U.ι ≫ X.π⟩, hsm, IsProjective.comp_isClosedImmersion _ _,
    fun x => ?_, ⟨U.ι,rfl⟩, inferInstanceAs (IsClosedImmersion U.ι), fun x => ?_⟩
  · change (U.ι ≫ X.π).rdim x = _
    rw [Scheme.Hom.rdim_comp,Scheme.Hom.rdim_of_etale,zero_add]
    exact x.property
  · change x ∈ Set.range U.ι ↔ _
    rw [Scheme.Opens.range_ι]
    rfl

omit [IsProjective X.π] in
private lemma piece_frob {n : ℕ} {f : SpecEnd X} (hf : FrobForm f n)
    {A : SchFT S.O} [Smooth A.π] {d : ℕ}
    {u : A ⟶ X} [IsClosedImmersion u.hom]
    (hu : ∀ x, x ∈ Set.range u.hom ↔ X.π.rdim x = d) :
    ∃ g : SpecEnd A, CommF g f u := by
  apply spec_lift (red u ≫ f) (red u)
  intro x
  rw [show act (red u) = u.pt from funext (act_red u), field_range, act_comp, act_red,
    hu,hf.rdim, ← hu, ← field_range]
  exact Set.mem_range_self x

/-- Purity for a cohomology theory as above, assuming trace and pencil geometry. -/
theorem pure [TraceFormula] [Pencil.Geometry] (T : Theory S)
    {n : ℕ} (hn : 0 < n) {f : SpecEnd X} (hf : FrobForm f n)
    (h0 : Function.Injective ((T.sp f).app 0)) :
    Coh.Pure (S.p^n) (T.sp f) := by
  have := (quasiCompact_iff_compactSpace X.π).mp inferInstance
  let := X.π.isLocallyConstant_rdim.range_finite.fintype
  choose A sm pr dim u cl hu using fun i : Set.range X.π.rdim =>
    exists_piece (X := X) i.val
  have union : UniquePart u :=
    fun x => ⟨⟨_,Set.mem_range_self x⟩, (hu _ x).mpr rfl,
      fun i hi => Subtype.ext ((hu i x).mp hi).symm⟩
  choose g comm using fun i => piece_frob hf (hu i)
  have coh i := (comm i).coh T
  have decomp := T.union union.partition
  exact decomp.pure coh (fun i =>
    T.coordinate_pure hn (dim i) (hf.coordinate.pre _ (comm i))
      (decomp.component_inj coh h0 i))

end Theory
end OAI.NumberTheory.Transcendence.Deep.Weil
