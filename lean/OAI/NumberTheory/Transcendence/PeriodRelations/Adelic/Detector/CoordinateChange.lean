module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector.Estimates
public import OAI.NumberTheory.Transcendence.Curves.PathTopology
public import OAI.NumberTheory.Transcendence.Curves.Punctured

/-!
# Changes of line

Changes of base parameter, restrictions, rescaling/direct connection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector

open Polynomial Matrix Path.Homotopic.Quotient Filter
open scoped Topology

variable {A : Base} {L : Line A} {T y : Type}
  [DecidableEq T] [Fintype T] [DecidableEq y] [Fintype y]
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

structure Switch (A A' : Base) where
  tau : qbar →+* qbar
  φ : A.B →+* A'.B
  comp (x : qbar) : φ (algebraMap qbar A.B x) = algebraMap qbar A'.B (tau x)

namespace Switch

variable {A' : Base} {L' : Line A'} (s : Switch A A')

abbrev pt (b : A'.Pt) : A.Pt := b.comp s.φ

@[simp]
lemma pt_emb (b : A'.Pt) : (s.pt b).emb = b.emb.comp s.tau := by
  ext x
  simp [pt, Base.Pt.emb, s.comp]

/-- Packs are related by pullback. -/
def Rel (P Q : Pack n) : Prop :=
  ∀ b : A'.Pt, P (s.pt b).emb (s.pt b).coord = Q b.emb b.coord

def scale (c : ℚ) : A.B[X] →+* A'.B[X] :=
  eval₂RingHom (C.comp s.φ) (C (algebraMap ℚ _ c) * X)

lemma scale_one : s.scale 1 = mapRingHom s.φ := by
  apply Polynomial.ringHom_ext
  · intro x; rw [scale, coe_eval₂RingHom, eval₂_C, coe_mapRingHom, map_C]; rfl
  · rw [scale, coe_eval₂RingHom, eval₂_X, coe_mapRingHom, map_X, map_one,map_one,one_mul]

lemma eval_scale (c : ℚ) (b : A'.Pt) (z : ℂ) (p : A.B[X]) :
    eval₂ b z (s.scale c p) = eval₂ (s.pt b) ((c:ℂ)*z) p := by
  suffices (eval₂RingHom b z).comp (s.scale c) =
      eval₂RingHom (s.pt b) ((c:ℂ)*z) from DFunLike.congr_fun this p
  apply Polynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply, scale, coe_eval₂RingHom, eval₂_C]
  · rw [RingHom.comp_apply, scale, coe_eval₂RingHom, coe_eval₂RingHom,
      coe_eval₂RingHom, eval₂_X, eval₂_mul, eval₂_X, eval₂_X, eval₂_C,
      RingHom.map_rat_algebraMap]
    simp

end Switch

variable {A' : Base} {L' : Line A'}

structure Rouser (L : Line A) (L' : Line A') extends Switch A A' where
  c : ℚ
  pos : 0 < c
  unit : IsUnit (L'.i (toSwitch.scale c L.Δ))

namespace Rouser

variable (s : Rouser L L')

lemma cpos : (0:ℝ) < s.c := by exact_mod_cast s.pos
lemma cn : (s.c:ℂ) ≠ 0 := by exact_mod_cast s.pos.ne'
lemma cnorm : ‖(s.c:ℂ)‖ = (s.c:ℝ) := by simp [abs_of_pos s.cpos]

def ψ : L.R →+* L'.R :=
  IsLocalization.Away.lift L.Δ (g := L'.i.comp (s.scale s.c)) s.unit

lemma on_poly (p : A.B[X]) : s.ψ (L.i p) = L'.i (s.scale s.c p) :=
  IsLocalization.Away.lift_eq L.Δ s.unit p

lemma maps {b : A'.Pt} {z : ℂ} (h : z ∈ L'.U b) :
    (s.c:ℂ)*z ∈ L.U (s.pt b) := by
  have e := (s.unit.map (L'.eval b ⟨z,h⟩)).ne_zero
  rw [Line.eval_poly, s.eval_scale] at e
  exact e

def point {b : A'.Pt} : C(L'.U b, L.U (s.pt b)) :=
  ⟨fun z => ⟨(s.c:ℂ)*z, s.maps z.property⟩,
    (continuous_const.mul continuous_subtype_val).subtype_mk _⟩

lemma eval {b : A'.Pt} (z : L'.U b) :
    (L'.eval b z).comp s.ψ = L.eval (s.pt b) (s.point z) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers L.Δ)
  apply DFunLike.ext; intro p
  rw [RingHom.comp_apply, RingHom.comp_apply,s.on_poly,Line.eval_poly, s.eval_scale,
    RingHom.comp_apply, Line.eval_poly]; rfl

lemma clear {b : A'.Pt} {r : ℝ} (h : L'.Clear b r) :
    L.Clear (s.pt b) ((s.c:ℝ)*r) := by
  intro z hz hr
  have e : (s.c:ℂ) * (z / (s.c:ℂ)) = z := mul_div_cancel₀ _ s.cn
  rw [← e]
  apply s.maps
  apply h _ (div_ne_zero hz s.cn)
  rw [norm_div, s.cnorm, div_lt_iff₀ s.cpos, mul_comm]; exact hr

abbrev anchor (o : L'.Anchor) : L.Anchor :=
  ⟨s.pt o.b, s.c * o.a, mul_pos s.pos o.pos, by
    rw [Rat.cast_mul,mul_left_comm]
    exact s.clear o.clear⟩

lemma point_z (o : L'.Anchor) : s.point o.z = (s.anchor o).z :=
  Subtype.ext (Rat.cast_mul (α:=ℂ) ..).symm

def send {o : L'.Anchor} {z : L'.U o.b} (p : o.Way z) :
    (s.anchor o).Way (s.point z) :=
  (p.map s.point).cast (s.point_z o).symm rfl

lemma send_trans {o : L'.Anchor} {z w : L'.U o.b} (p : o.Way z)
    (q : Path.Homotopic.Quotient z w) :
    s.send (p.trans q) = (s.send p).trans (q.map s.point) := by
  unfold send
  rw [Curves.πpath.map_trans, Curves.πpath.cast_trans _ _ _ rfl, cast_rfl_rfl]

def loop {o : L'.Anchor} (p : o.Way o.z) : (s.anchor o).Way (s.anchor o).z :=
  (p.map s.point).cast (s.point_z o).symm (s.point_z o).symm

lemma loop_refl (o : L'.Anchor) : s.loop (.refl o.z) = .refl _ := by
  have h {Z : Type} [TopologicalSpace Z] {z w : Z} (e : z = w) :
      (Path.Homotopic.Quotient.refl w).cast e e = .refl z := by subst z; simp
  rw [loop, Curves.πpath.map_refl, h]

lemma read_loop {o : L'.Anchor} (p : o.Way o.z) (f : Frames (s.anchor o) n) :
    f (s.send p) = f (s.loop p) := by
  have h {z w : L.U (s.anchor o).b} (q : (s.anchor o).Way z) (e : w = z) :
      f q = f (q.cast rfl e) := by subst w; simp
  rw [h _ (s.point_z o).symm, send, Path.Homotopic.Quotient.cast_cast]; rfl

open Analytic Topology in
lemma paths_surj {b : A'.Pt} (z w : L'.U b) :
    Function.Surjective (fun p : Path.Homotopic.Quotient z w => p.map s.point) := by
  have hd := pureDim_complex.subtype (L.open_U (s.pt b))
  have := hd.cManifold
  let e := Homeomorph.mulLeft₀ _ s.cn
  refine (paths_removal (fun z => by rw [(hd z).cdim_eq]; decide) s.point ?_ ?_).2.2 z w
  · exact (IsInducing.of_comp_iff .subtypeVal).mp (e.isInducing.comp .subtypeVal)
  · refine ((L'.finite_compl_U b).countable.preimage
      (e.symm.injective.comp (Subtype.val_injective (p:=fun z => z ∈ L.U (s.pt b))))).mono ?_
    intro z hz hz'
    exact hz ⟨⟨_,hz'⟩,Subtype.ext (e.apply_symm_apply z)⟩

lemma loop_surj (o : L'.Anchor) : Function.Surjective (s.loop (o:=o)) := by
  intro p
  obtain ⟨q,h⟩ := s.paths_surj o.z o.z (p.cast (s.point_z o) (s.point_z o))
  refine ⟨q,?_⟩
  dsimp only at h
  rw [loop,h,Path.Homotopic.Quotient.cast_cast,cast_rfl_rfl]

lemma dist_mul (x y : ℂ) :
    dist ((s.c:ℂ)*x) ((s.c:ℂ)*y) = (s.c:ℝ) * dist x y := by
  rw [dist_eq_norm, ← mul_sub, norm_mul, s.cnorm, dist_eq_norm]

lemma ball {b : A'.Pt} {z : ℂ} {r : ℝ} (h : Metric.ball z r ⊆ L'.U b) :
    Metric.ball ((s.c:ℂ)*z) ((s.c:ℝ)*r) ⊆ L.U (s.pt b) := by
  intro w hw
  let e := Homeomorph.mulLeft₀ _ s.cn
  rw [← e.apply_symm_apply w] at *
  apply s.maps (h _)
  exact (mul_lt_mul_iff_right₀ s.cpos).mp (by rw [← s.dist_mul]; exact hw)

lemma inBall {z w : ℂ} {r : ℝ} (h : w ∈ Metric.ball z r) :
    (s.c:ℂ)*w ∈ Metric.ball ((s.c:ℂ)*z) ((s.c:ℝ)*r) := by
  rw [Metric.mem_ball,s.dist_mul,mul_lt_mul_iff_right₀ s.cpos]
  exact h

variable {o : L'.Anchor}

def path {z : L'.U o.b} (p : Path o.z z) : Path (s.anchor o).z (s.point z) :=
  (p.map s.point.continuous).cast (s.point_z o).symm rfl

lemma near {z : L'.U o.b} {p : Path o.z z} (hp : Near p) : Near (s.path p) := by
  obtain ⟨r,hr,hp⟩ := hp
  refine ⟨_,s.clear hr,fun t => ?_⟩
  change ‖(s.c:ℂ)*_‖ < _
  rw [norm_mul,s.cnorm,mul_lt_mul_iff_right₀ s.cpos]
  exact hp t

def frame (f : Frames (s.anchor o) n) : Frames o n :=
  fun {_} p => f (s.send p)

lemma onDisks {f : Frames (s.anchor o) n}
    {P : L.U (s.anchor o).b → (ℂ → Matrix n n ℂ) → Prop}
    {Q : L'.U o.b → (ℂ → Matrix n n ℂ) → Prop}
    (h : f.OnDisks P)
    (e : ∀ w f₀, P (s.point w) f₀ → Q w (fun x => f₀ ((s.c:ℂ)*x))) :
    (s.frame f).OnDisks Q := by
  intro z p r hr hd
  obtain ⟨f₀,hf,E⟩ := h (s.send p) (mul_pos s.cpos hr) (s.ball hd)
  refine ⟨fun x => f₀ ((s.c:ℂ)*x), fun w hw => e w f₀ (hf (s.inBall hw)),
    fun w l hl => ?_⟩
  rw [frame,s.send_trans]
  exact E (l.map s.point.continuous) (fun t => s.inBall (hl t))

lemma holo {f : Frames (s.anchor o) n} (h : f.Holo) : (s.frame f).Holo := by
  refine s.onDisks h (fun w f₀ hf i j => ?_)
  exact (hf i j).comp (w:ℂ) (f:=fun x => (s.c:ℂ)*x) (differentiableAt_id.const_mul _)

def conn (G : Matrix n n L.R) : Matrix n n L'.R :=
  algebraMap ℚ L'.R s.c • G.map s.ψ

omit [DecidableEq n] [Fintype n] in
lemma conn_eval (G : Matrix n n L.R) {b : A'.Pt} (w : L'.U b) :
    (s.conn G).map (L'.eval b w) = (s.c:ℂ) • G.map (L.eval (s.pt b) (s.point w)) := by
  rw [← s.eval]
  ext i j
  rw [conn,map_apply,Matrix.smul_apply,map_apply,smul_eq_mul,_root_.map_mul,
    RingHom.map_rat_algebraMap,Matrix.smul_apply]
  rfl

lemma along {f : Frames (s.anchor o) n} {G : Matrix n n L.R} (h : f.Along G) :
    (s.frame f).Along (s.conn G) := by
  refine s.onDisks h (fun w f₀ hf i j => ?_)
  have d : HasDerivAt (fun x => (s.c:ℂ)*x) (s.c:ℂ) (w:ℂ) := by
    simpa only [mul_one] using (hasDerivAt_id' (w:ℂ)).const_mul (s.c:ℂ)
  rw [s.conn_eval,Matrix.smul_mul,Matrix.smul_apply]
  exact (hf i j).scomp _ (h:=fun x => (s.c:ℂ)*x) d

def photo (p : Photo (s.anchor o) T y) : Photo o T y where
  f := s.frame p.f
  F := p.F
  block11 _ _ := p.block11 _
  block21 _ _ := p.block21 _
  eta := p.eta
  sheet q _ := s.frame (p.sheet q)
  change _ _ _ := p.change _ _

lemma photo_start (p : Photo (s.anchor o) T y) :
    (s.photo p).v.start = p.v.start := by
  change p.f (s.send _) = _
  rw [s.read_loop _ p.f,s.loop_refl]

lemma photo_small {p : Photo (s.anchor o) T y} {C : ℝ} (h : p.v.Small C) :
    (s.photo p).v.Small C := by
  unfold View.Small; rw [s.photo_start]; exact h

omit [DecidableEq n] [Fintype n] in
lemma photo_rows (p : Photo (s.anchor o) T y) (J : Matrix T n A.B) :
    (s.photo p).v.rows (J.map s.φ) = p.v.rows J := rfl

lemma photo_spans {p : Photo (s.anchor o) T y} (h : p.v.Spans) :
    (s.photo p).v.Spans := by
  unfold View.Spans at *
  apply top_unique
  rw [← h]
  apply Submodule.span_mono
  rintro _ ⟨r,rfl⟩
  obtain ⟨q,rfl⟩ := s.loop_surj o r
  refine ⟨q,?_⟩
  change (p.f (s.send q)).val *ᵥ _ = _
  rw [s.read_loop _ p.f]; rfl

abbrev mult : A'.B := algebraMap ℚ A'.B s.c
abbrev reciprocal : A'.B := algebraMap ℚ A'.B s.c⁻¹

lemma eval_mult (b : A'.Pt) : b s.mult = (s.c:ℂ) :=
  b.map_rat_algebraMap _

lemma eval_reciprocal (b : A'.Pt) : b s.reciprocal = (s.c:ℂ)⁻¹ := by
  unfold reciprocal
  rw [b.map_rat_algebraMap, map_inv₀]; rfl

def ray (r : Ray A) : Ray A' :=
  ⟨r.pole, fun j => s.reciprocal^r.pole * s.mult^j * s.φ (r.c j)⟩

lemma shows {r : Ray A} {b : A'.Pt} {z x : ℂ}
    (h : r.Shows (s.pt b) ((s.c:ℂ)*z) x) :
    (s.ray r).Shows b z x := by
  have h' := h.mul_left ((s.c:ℂ)⁻¹ ^ r.pole)
  rw [mul_pow,inv_pow, _root_.mul_assoc ((s.c:ℂ)^_), ← _root_.mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ s.cn), one_mul] at h'
  refine h'.congr_fun (fun j => ?_)
  change z ^ _ * b (_ * _) = _
  rw [_root_.map_mul, _root_.map_mul, map_pow, map_pow,
    s.eval_reciprocal, s.eval_mult, mul_pow, inv_pow]
  unfold Switch.pt
  rw [RingHom.comp_apply]; ring

def kit (d : Kit L T y) : Kit L' T y where
  core := ⟨s.conn d.core.G, fun j i => s.mult^j * s.φ (d.core.probe j i)⟩
  cog q _ := ⟨s.ψ ∘ (d.cog q).moments, s.ray ∘ (d.cog q).ray⟩

lemma works {d : Kit L T y} {p : Photo (s.anchor o) T y}
    (h : d.Works p.v) : (s.kit d).Works (s.photo p).v := by
  refine ⟨⟨s.along h.core.along,?_,?_⟩,
    fun q _ => ⟨s.holo (h.cog q).holo,?_,?_⟩⟩
  · intro z a a' w l
    change (p.f (s.send _))⁻¹ * p.f (s.send _) = _
    rw [s.send_trans,s.send_trans]
    exact h.core.trips _ _ _
  · intro z l hl
    refine (h.core.cusp (s.path l) (s.near hl)).congr_fun (fun j => ?_)
    ext i
    change (z:ℂ)^j * o.b (_ * _) = ((s.c:ℂ)*z)^j * _
    rw [_root_.map_mul,map_pow,s.eval_mult,mul_pow,
      ← _root_.mul_assoc, mul_comm ((z:ℂ)^j)]
    rfl
  · intro l z a
    change ((L'.eval o.b z).comp s.ψ) _ = _
    rw [s.eval]
    exact (h.cog q).moments l (s.send a)
  · intro i z l hl
    exact s.shows ((h.cog q).ray i (s.path l) (s.near hl))

open scoped Pointwise in
private lemma stage {S : Submodule O A.B} (fg : S.FG) :
    ∃ M : Submodule O A'.B, M.FG ∧ 1 ∈ M ∧ s.mult ∈ M ∧ s.reciprocal ∈ M ∧
      ∀ {i : ℕ} {x}, x ∈ S ^ i → s.φ x ∈ M ^ i := by
  classical
  obtain ⟨t,rfl⟩ := fg
  let E : Set A'.B := insert 1 (insert s.mult (insert s.reciprocal (s.φ '' t)))
  refine ⟨Submodule.span O E, Submodule.fg_span
    ((((t.finite_toSet.image _).insert _).insert _).insert _),
    Submodule.subset_span (by simp [E]), Submodule.subset_span (by simp [E]),
    Submodule.subset_span (by simp [E]), ?_⟩
  simp only [Submodule.span_pow]
  intro i x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    apply Submodule.subset_span
    have sub : s.φ '' (t:Set A.B) ⊆ E := fun _ h => Or.inr (Or.inr (Or.inr h))
    apply Set.pow_subset_pow sub (Or.inl rfl) le_rfl
    rw [← Set.image_pow]
    exact ⟨_,hx,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ X Y => rw [map_add]; exact Submodule.add_mem _ X Y
  | smul a x _ X =>
    let b : O := ⟨s.tau a, IsIntegral.map_of_comp_eq (.id ℤ) s.tau (Subsingleton.elim ..)
      (show IsIntegral ℤ (a:qbar) from a.property)⟩
    rw [Algebra.smul_def,_root_.map_mul,IsScalarTower.algebraMap_apply O qbar A.B,s.comp]
    have H := Submodule.smul_mem _ b X
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply O qbar A'.B] at H
    exact H

omit [DecidableEq T] [Fintype T] [DecidableEq y] [Fintype y] in
lemma easy {d : Kit L T y} (h : d.Easy) : (s.kit d).Easy := by
  constructor
  · obtain ⟨S,fg,_,H⟩ := h.core
    obtain ⟨M,fm,hm,hc,_,grow⟩ := s.stage fg
    refine ⟨M ^ 2,fm.pow 2, by simpa using M.pow_mem_pow hm 2, fun j i => ?_⟩
    rw [← pow_mul]
    apply pow_le_pow_right₀ (Submodule.one_le.mpr hm)
      (show j + (j+1) ≤ 2*(j+1) by omega)
    rw [pow_add]
    exact Submodule.mul_mem_mul (M.pow_mem_pow hc j) (grow (H j i))
  · obtain ⟨S,fg,_,H⟩ := h.cog
    obtain ⟨M,fm,hm,hc,hr,grow⟩ := s.stage fg
    refine ⟨M ^ 2,fm.pow 2, by simpa using M.pow_mem_pow hm 2, fun q _ i => ?_⟩
    obtain ⟨K,k,kpos,h⟩ := H q i
    let r := (d.cog q).ray i
    refine ⟨K+r.pole,k,kpos,fun j => ?_⟩
    rw [← pow_mul]
    apply pow_le_pow_right₀ (Submodule.one_le.mpr hm)
      (show r.pole+j+(j+K) ≤ 2*(j+(K+r.pole)) by omega)
    change (k:A'.B) * (_ * s.φ _) ∈ _
    rw [pow_add,pow_add,mul_left_comm, ← map_natCast s.φ k, ← _root_.map_mul]
    exact Submodule.mul_mem_mul
      (Submodule.mul_mem_mul (M.pow_mem_pow hr _) (M.pow_mem_pow hc _))
      (grow (h j))

variable {P Q : Pack n} {t : ℂˣ} {J : Matrix T n A.B} {d : Kit L T y}

lemma for_photo (e : s.Rel P Q)
    {p : Photo (s.anchor o) T y} (h : d.For P t J p.v) :
    (s.kit d).For Q t (J.map s.φ) (s.photo p).v := by
  refine ⟨s.works h.1,?_⟩
  unfold View.Reads
  rw [← e (s.photo p).v.o.b,s.photo_rows]
  exact h.2

lemma high (e : s.Rel P Q) {b : A'.Pt} (h : HighAt (d.For P t J) (s.pt b)) :
    HighAt ((s.kit d).For Q t (J.map s.φ)) b := by
  obtain ⟨o,rfl,-⟩ := L'.exists_anchor b
  obtain ⟨p,hp,sp⟩ := h.photo (s.anchor o)
  exact ⟨(s.photo p).v,s.for_photo e hp,rfl,s.photo_spans sp⟩

lemma low (e : s.Rel P Q) (h : HasLow (d.For P t J) J) :
    HasLow ((s.kit d).For Q t (J.map s.φ)) (J.map s.φ) := by
  classical
  obtain ⟨E,h⟩ := h
  obtain ⟨S,hS⟩ := Base.continuous_values (s.φ A.u)
  refine ⟨E.image s.tau ∪ S, fun o ho => ?_⟩
  have hc : L.Clear (s.anchor o).b (5 * (s.anchor o).a) := by
    change L.Clear (s.pt o.b) (5 * ((s.c * o.a:ℚ):ℝ))
    rw [Rat.cast_mul,mul_left_comm]
    exact s.clear ho
  obtain ⟨C,M,U,hU,mem,hM,h⟩ := h (s.anchor o) hc
  obtain ⟨f,hf,ef⟩ := hS o.b.emb
  refine ⟨C, M ∘ f, _, hf.isOpen_inter_preimage (A'.open_ordinary _) hU,
    ⟨o.b.ordinary,?_⟩, hM.comp (hf.mono Set.inter_subset_left)
      (fun _ hx => hx.2), fun w a b c => ?_⟩
  · rw [Set.mem_preimage,ef o.b (fun _ _ => rfl)]
    exact mem
  · have eq : f w.b.coord = (s.anchor w).b.coord :=
      ef w.b (fun _ hx => b (Finset.mem_union_right _ hx))
    have emb : Set.EqOn (s.pt w.b).emb (s.pt o.b).emb ↑E := by
      rw [s.pt_emb,s.pt_emb]
      exact fun x hx => b (Finset.mem_union_left _ (Finset.mem_image_of_mem s.tau hx))
    obtain ⟨v,hv,ov,r,sm⟩ := h (s.anchor w)
      (congrArg (s.c * ·) a) emb (eq ▸ c.2)
    obtain ⟨p,rfl⟩ := v.exists_photo ov
    refine ⟨(s.photo p).v,s.for_photo e hv,rfl,?_,s.photo_small sm⟩
    rw [s.photo_rows,r,Function.comp_apply,eq]

lemma fits (e : s.Rel P Q) {b : A'.Pt} (h : d.Fits P t J (s.pt b)) :
    (s.kit d).Fits Q t (J.map s.φ) b :=
  ⟨s.easy h.easy,s.high e h.high,s.low e h.low⟩

end Rouser

def Switch.line (s : Switch A A') (L : Line A) : Line A' where
  Δ := L.Δ.map s.φ
  sep := L.sep.map
  lc := by
    have h := L.lc.map s.φ
    rwa [leadingCoeff_map_of_leadingCoeff_ne_zero _ h.ne_zero]
  dvd := by
    have h := map_dvd (mapRingHom s.φ) L.dvd
    simpa using h

lemma Switch.bench (s : Switch A A') {P Q : Pack n} {b : A'.Pt}
    (e : s.Rel P Q) (h : Benched P (s.pt b)) : Benched Q b := by
  obtain ⟨L,T,y,_,_,_,_,d,t,J,h⟩ := h
  let r : Rouser L (s.line L) := ⟨s,1,one_pos,by
    rw [s.scale_one]
    exact IsLocalization.Away.algebraMap_isUnit (s.line L).Δ⟩
  exact ⟨_,_,_,_,_,_,_,_,_,_,r.fits e h⟩

namespace Switch

variable (τ : qbar →+* qbar) (f : qbar[X])
variable (h : (A.D.map τ).comp f ∣ A'.D)

/-- Twist and reparameterize. -/
def along (τ : qbar →+* qbar) (f : qbar[X]) (h : (A.D.map τ).comp f ∣ A'.D) :
    Switch A A' := by
  let g := (algebraMap qbar[X] A'.B).comp
    ((eval₂RingHom C f).comp (mapRingHom τ))
  have hg : IsUnit (g A.D) :=
    isUnit_of_dvd_unit (map_dvd (algebraMap qbar[X] A'.B) h) (IsLocalization.Away.algebraMap_isUnit A'.D)
  refine ⟨τ, IsLocalization.Away.lift A.D hg, fun x => ?_⟩
  rw [IsScalarTower.algebraMap_apply qbar qbar[X] A.B, IsLocalization.Away.lift_eq]
  change g (C x) = _
  dsimp only [g]
  rw [RingHom.comp_apply,RingHom.comp_apply, coe_mapRingHom, map_C,
    coe_eval₂RingHom,eval₂_C, IsScalarTower.algebraMap_apply qbar qbar[X] A'.B]; rfl

lemma along_emb (b : A'.Pt) :
    ((along τ f h).pt b).emb = b.emb.comp τ :=
  pt_emb (along τ f h) b

lemma along_u : (along τ f h).φ A.u = algebraMap qbar[X] A'.B f := by
  unfold along Base.u
  dsimp only
  rw [IsLocalization.Away.lift_eq,RingHom.comp_apply,RingHom.comp_apply,
    coe_mapRingHom,map_X,coe_eval₂RingHom,eval₂_X]

lemma along_coord (b : A'.Pt) :
    ((along τ f h).pt b).coord = eval₂ b.emb b.coord f := by
  rw [Base.Pt.coord,pt,RingHom.comp_apply,along_u,b.on_poly]

def shrink (h : A.D ∣ A'.D) : Switch A A' :=
  along (.id _) X (by simpa using h)

variable (d : A.D ∣ A'.D)

lemma shrink_emb (b : A'.Pt) : ((shrink d).pt b).emb = b.emb := by
  rw [shrink,along_emb]; rfl

lemma shrink_coord (b : A'.Pt) : ((shrink d).pt b).coord = b.coord := by
  rw [shrink,along_coord,eval₂_X]

lemma shrink_rel (P : Pack n) : (shrink d).Rel P P := by
  intro b; rw [shrink_emb,shrink_coord]

lemma shrink_valid (h : A.Valid) (h' : A'.Valid) (σ) :
    (shrink d).pt (h'.pt σ) = h.pt σ := by
  apply Base.Pt.ext
  · simp only [shrink_emb,Base.Valid.pt,Base.pt_emb]
  · simp only [shrink_coord,Base.Valid.pt,Base.pt_coord]

end Switch

def Base.meet (A A' : Base) : Base :=
  ⟨A.D * A'.D, mul_ne_zero A.ne A'.ne⟩

lemma Base.Valid.meet (h : A.Valid) (h' : A'.Valid) :
    (A.meet A').Valid := by
  simpa [Valid,Base.meet,mul_ne_zero_iff] using And.intro h h'

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector
