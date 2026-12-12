module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.SpreadDefs
import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryFiniteness
import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryBasic
import OAI.NumberTheory.Transcendence.Groups.Group.Descent
import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
import OAI.NumberTheory.Transcendence.Groups.Affine.Rational

/-!
# A power quasisection for a central cover

For N the order of the kernel of q : H → G, the N-th power map
on H factors through q. By descent we get a rational-coefficient
polynomial expression. Used several times: to prove openness
on p-adic points, to spread infinitesimal lifting, and for unipotents.

`Cover.PowerCert` specifies a solution (checked over ℂ).
We also give an evaluation lemma over any ℚ-algebra embedding into ℂ.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Matrix

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G}

namespace Cover

variable {A : Type} [CommRing A]

abbrev PowerPoly (c : Cover G) (A : Type) [CommRing A] :=
  Bool × Fin c.m × Fin c.m → MvPolynomial (Bool × n × n) A

def PowerCert (c : Cover G) [Algebra A ℂ] (N : ℕ) (a : c.PowerPoly A) : Prop :=
  ∀ y ∈ c.H.pts ℂ, ∀ i,
    MvPolynomial.aeval (glEntries (c.q y)) (a i) = glEntries (y ^ N) i

namespace Isogeny

variable (h : c.Isogeny ℂ)

include h

lemma order_pos : 0 < (c.Z ℂ).ncard :=
  (Set.ncard_pos h.finite).mpr ⟨1,h.one_Z⟩

lemma powerCert : ∃ a : c.PowerPoly ℚ, c.PowerCert (c.Z ℂ).ncard a := by
  let N := (c.Z ℂ).ncard
  choose y hy using (show ∀ x : G.group ℂ, (c.fiber x.val).Nonempty from
    fun x => h.surj (h.target.mem.mp x.prop))
  let f (x : G.group ℂ) := y x ^ N
  have eq (x : G.group ℂ) {z} (hz : z ∈ c.fiber x.val) : f x = z ^ N := by
    have hm := h.inv_mul_Z hz (hy x)
    exact (congrArg (· ^ N) (mul_inv_cancel_left z (y x)).symm).trans
      (by rw [(h.central hm hz.1).symm.mul_pow, Residual.kernel_pow h.toIsHom hm, mul_one])
  have reg : Regular f := by
    have : Affine (G.group ℂ) := h.target.closed.affine
    have : Affine (c.H.group ℂ) := h.source.closed.affine
    apply Regular.of_comp_surjective _ h.regular h.surjective
    apply (show Regular (fun y : c.H.group ℂ => y.val ^ N) by fun_prop).congr
    intro z
    exact (eq (h.hom z) ⟨h.source.mem.mp z.prop,rfl⟩).symm
  have rat : RationalOn ℚ (s := (G.group ℂ : Set (GL n ℂ))) f := by
    intro σ _ x hx hx'
    have hm := (h.twist_fiber σ x).mapsTo (hy ⟨x,hx⟩)
    rw [eq ⟨_,hx'⟩ hm, ← twist_pow]
  have rat' := equivariantOver_glEntries.comp_rationalOn rat
  have aux (i) := ((zInducing_glEntries.restrict _).regular_rationalOn_iff
      (equivariantOver_glEntries.restrict _) h.target.definedOver).mp
    ⟨(regular_glEntries.comp reg).apply i,
      fun σ e x hx hx' => congrFun (rat' σ e x hx hx') i⟩
  choose a ha using aux
  refine ⟨a, fun z hz i => ?_⟩
  let x := h.hom ⟨z,h.source.mem.mpr hz⟩
  exact (ha i x).trans (congrArg (glEntries · i) (eq x ⟨hz,rfl⟩))

end Isogeny

end Cover

/-! ## Checking identities jointly -/

variable {R : Type} [CommRing R]

local notation "GLm" => GeneralLinearGroup.map

theorem inj_glEntries : Function.Injective (glEntries : GL n R → _) :=
  fun _ _ h => Units.ext (Matrix.ext fun i j => congrFun h (false,i,j))

lemma Cover.mapsTo_iff_entries {y : GL (Fin c.m) R} {x : GL n R} :
    c.MapsTo y x ↔ glEntries x = glEntries y ∘ c.locIdx := by
  constructor
  · intro h
    funext ⟨b,i,j⟩
    cases b
    · exact congrFun (congrFun h.val i) j
    · exact congrFun (congrFun h.inv i) j
  · exact fun h => ⟨Matrix.ext fun i j => congrFun h (false,i,j),
      Matrix.ext fun i j => congrFun h (true,i,j)⟩

variable {I : Type} {S : I → Type} [∀ i, CommRing (S i)]

def JointTest (f : ∀ i, R →+* S i) : Prop :=
  ∀ ⦃x y⦄, (∀ i, f i x = f i y) → x = y

namespace JointTest

variable {f : ∀ i, R →+* S i} (sep : JointTest f)
include sep

lemma mem {x} : x ∈ G.pts R ↔ ∀ i, GLm (f i) x ∈ G.pts (S i) :=
  ⟨fun h i => G.map_mem (f i) h,
   fun h p hp => sep (fun i => by rw [← aeval_glEntries_map_int, h i p hp, map_zero])⟩

omit [DecidableEq n] [Fintype n] in
lemma matrix {x y : Matrix n n R}
    (h : ∀ i, x.map (f i) = y.map (f i)) : x = y :=
  Matrix.ext fun _ _ => sep fun i => congrFun (congrFun (h i) _) _

lemma gl {x y : GL n R} (h : ∀ i, GLm (f i) x = GLm (f i) y) : x = y :=
  Units.ext (sep.matrix (fun i => congrArg Units.val (h i)))

lemma descend (x : ∀ i, GL n (S i)) (w : Bool × n × n → R)
    (h : ∀ i j, glEntries (x i) j = f i (w j)) :
    ∃ y : GL n R, glEntries y = w ∧ ∀ i, GLm (f i) y = x i := by
  let a := Matrix.of fun k l => w (false,k,l)
  let b := Matrix.of fun k l => w (true,k,l)
  have ha (i) : a.map (f i) = (x i).val := Matrix.ext fun k l => (h i (false,k,l)).symm
  have hb (i) : b.map (f i) = (x i).inv := Matrix.ext fun k l => (h i (true,k,l)).symm
  have ab : a * b = 1 := sep.matrix fun i => by
    rw [Matrix.map_mul, ha, hb, Units.val_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have ba : b * a = 1 := sep.matrix fun i => by
    rw [Matrix.map_mul, ha, hb, Units.inv_val, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨⟨a,b,ab,ba⟩, ?_, fun i => Units.ext (ha i)⟩
  funext ⟨b,k,l⟩
  cases b <;> rfl

lemma isGroup (h : ∀ i, G.IsGroup (S i)) : G.IsGroup R where
  one_mem := sep.mem.mpr fun i => by rw [map_one]; exact (h i).one_mem
  mul_mem _ _ hx hy := sep.mem.mpr fun i => by
    rw [map_mul]
    exact (h i).mul_mem (G.map_mem _ hx) (G.map_mem _ hy)
  inv_mem _ hx := sep.mem.mpr fun i => by
    rw [map_inv]
    exact (h i).inv_mem (G.map_mem _ hx)

lemma isHom (h : ∀ i, c.IsHom (S i)) : c.IsHom R := by
  have src := sep.isGroup fun i => (h i).source
  have m {y} (hy : y ∈ c.H.pts R) : c.MapsTo y (c.q y) := by
    obtain ⟨x,e,-⟩ := sep.descend (fun i => c.q (GLm (f i) y))
      (glEntries y ∘ c.locIdx) (fun i j => by
        rw [Cover.mapsTo_iff_entries.mp ((h i).mapsTo (c.H.map_mem _ hy)), glEntries_map]
        rfl)
    rw [(Cover.mapsTo_iff_entries.mpr e).q_eq]
    exact Cover.mapsTo_iff_entries.mpr e
  refine ⟨src, sep.isGroup (fun i => (h i).target), fun _ hy => m hy,
    fun _ hy => sep.mem.mpr fun i => ?_, fun _ _ hx hy => sep.gl fun i => ?_⟩
  · rw [← ((m hy).map _).q_eq]
    exact (h i).q_mem (c.H.map_mem _ hy)
  · rw [map_mul, ← ((m hx).map _).q_eq, ← ((m hy).map _).q_eq,
      ← ((m (src.mul_mem hx hy)).map _).q_eq, map_mul]
    exact (h i).q_mul (c.H.map_mem _ hx) (c.H.map_mem _ hy)

end JointTest

namespace Cover

/-! ## Evaluating the power map -/

variable {A : Type} [CommRing A] [Algebra A R]
variable {N : ℕ} {a : c.PowerPoly A}

variable (R) in
structure PowerSpec (c : Cover G) (N : ℕ) (a : c.PowerPoly A) : Prop where
  hom : c.IsHom R
  pq (y : GL (Fin c.m) R) (hy : y ∈ c.H.pts R) (j) :
    MvPolynomial.aeval (glEntries (c.q y)) (a j) = glEntries (y ^ N) j
  qp {x : GL n R} (hx : x ∈ G.pts R) :
    ∃ y ∈ c.H.pts R, c.q y = x ^ N ∧
      ∀ j, glEntries y j = MvPolynomial.aeval (glEntries x) (a j)

lemma PowerCert.spec [Algebra A ℂ] (ha : c.PowerCert N a) (h : c.Isogeny ℂ) :
    c.PowerSpec ℂ N a where
  hom := h.toIsHom
  pq := ha
  qp hx := by
    obtain ⟨z,hz,rfl⟩ := h.surj hx
    exact ⟨_, h.source.mem.mp (pow_mem (c.H.pts_subset hz) N), Residual.q_pow h.toIsHom hz N,
      fun j => (ha _ hz j).symm⟩

lemma PowerSpec.descend [∀ i, Algebra A (S i)]
    (f : ∀ i, R →ₐ[A] S i) (sep : JointTest (fun i => (f i).toRingHom))
    (h : ∀ i, c.PowerSpec (S i) N a) :
    c.PowerSpec R N a := by
  have hom := sep.isHom fun i => (h i).hom
  refine ⟨hom, fun y hy j => sep fun i => ?_, fun {x} hx => ?_⟩
  · change f i _ = f i _
    rw [← aeval_glEntries_map,
      ← hom.q_map _ hy, (h i).pq _ (c.H.map_mem _ hy), ← map_pow, glEntries_map]
    rfl
  · choose z hz hq he using (fun i => (h i).qp (G.map_mem (f i).toRingHom hx))
    obtain ⟨y,hy,ez⟩ := sep.descend z _ (fun i j => (he i j).trans
      (aeval_glEntries_map (f i) _ _))
    have ym := sep.mem.mpr fun i => (ez i).symm ▸ hz i
    exact ⟨y, ym, sep.gl fun i => by rw [← hom.q_map _ ym, ez, hq, map_pow],
      congrFun hy⟩

lemma PowerCert.of_embedding [Algebra A ℂ] (ha : c.PowerCert N a)
    (h : c.Isogeny ℂ) (f : R →ₐ[A] ℂ) (hf : Function.Injective f) :
    c.PowerSpec R N a :=
  PowerSpec.descend (fun _ : Unit => f) (fun _ _ e => hf (e ())) (fun _ => ha.spec h)

namespace PowerSpec

variable (P : c.PowerSpec R N a)

def eval {x} (hx : x ∈ G.pts R) : GL (Fin c.m) R :=
  (P.qp hx).choose

lemma eval_mem {x} (hx : x ∈ G.pts R) :
    P.eval hx ∈ c.H.pts R := (P.qp hx).choose_spec.1

lemma q_eval {x} (hx : x ∈ G.pts R) :
    c.q (P.eval hx) = x ^ N := (P.qp hx).choose_spec.2.1

lemma entries {x} (hx : x ∈ G.pts R) (j) :
    glEntries (P.eval hx) j = MvPolynomial.aeval (glEntries x) (a j) :=
  (P.qp hx).choose_spec.2.2 j

lemma eval_q {y} (hy : y ∈ c.H.pts R) :
    P.eval (P.hom.q_mem hy) = y ^ N :=
  inj_glEntries (funext fun j => (P.entries _ j).trans (P.pq _ hy j))

lemma eval_one :
    P.eval P.hom.target.one_mem = 1 := by
  simpa only [P.hom.q_one, one_pow] using P.eval_q P.hom.source.one_mem

lemma map_eval {T : Type} [CommRing T] [Algebra A T] (Q : c.PowerSpec T N a)
    (f : R →ₐ[A] T) {x} (hx : x ∈ G.pts R) :
    GLm f.toRingHom (P.eval hx) = Q.eval (G.map_mem f.toRingHom hx) := by
  apply inj_glEntries
  funext j
  rw [glEntries_map, Function.comp_apply, P.entries, Q.entries, aeval_glEntries_map]
  rfl

end PowerSpec
end Cover
end OAI.NumberTheory.Transcendence.MumfordTate.J
