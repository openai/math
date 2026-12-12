module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorReduction
public import OAI.NumberTheory.Transcendence.Geo.Log.Contract
public import OAI.NumberTheory.Transcendence.Deep.CDGA.Cx
public import Mathlib.Data.Finset.Sort

/-!
# Evaluation on the cube

On absolute forms of each box ring, evaluation along the base direction
and active directions defines a listening functional. We'll see this gives
an `Echo` on the finite-level cube.

We're using *absolute* forms here; later our relative bases are always
quotients or localizations of ℤ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector

open CategoryTheory

variable {n : ℕ}

open Opposite

abbrev ad (A : Type) [CommRing A] := Diff.abs (Prelog.triv A)

section

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

lemma allow (f : A →+* B) : (ad A).Allows (ad B) (Prelog.trivHom _ f) :=
  Diff.allows_abs ..

def adMap (f : A →+* B) : (ad A).cdga.Hom (ad B).cdga :=
  (allow f).map

lemma adMap_id : adMap (RingHom.id A) = .id _ :=
  Diff.Allows.map_id

lemma adMap_comp (g : B →+* C) (f : A →+* B) :
    adMap (g.comp f) = (adMap g).comp (adMap f) :=
  (allow g).map_comp (allow f)

variable (D : A →+ A) (h : ∀ x y, D (x*y) = x * D y + y * D x)

lemma adDer (D : A →+ A) (h : ∀ x y, D (x*y) = x * D y + y * D x) :
    (ad A).IsDeriv (RingHom.id A) D (fun _ => (0:A)) where
  add := map_add _
  mul := h
  log_mul _ _ := (zero_add _).symm
  α _ := by
    have := h 1 1
    simp at this
    change D 1 = _
    simp [this]
  const := False.elim
  logConst := False.elim
  chain := False.elim

def adVector : (ad A).Omega →ₗ[A] A := (adDer D h).lift

lemma adVector_dx (x) : adVector D h ((ad A).dx x) = D x :=
  (adDer D h).lift_dx x

lemma ad_triv_unit (x : (Prelog.triv A).M) : IsUnit ((Prelog.triv A).α x) := isUnit_one

abbrev adV (A : Type) [CommRing A] := (ad A).Omega →ₗ[A] A

lemma eval_adMap_scale {I : Type*}
    (f : A →+* B) (z : B)
    (base : adV A) (tor : I → adV A)
    (base' : adV B) (tor' : I → adV B)
    (hb : ∀ x, base' ((ad B).dx (f x)) = z * f (base ((ad A).dx x)))
    (ht : ∀ i x, tor' i ((ad B).dx (f x)) = z * f (tor i ((ad A).dx x)))
    (l : List I) (a : (ad A).Forms) :
    (ad B).eval (base' :: l.map tor') ((adMap f).f a) =
      z^(l.length+1) * f ((ad A).eval (base :: l.map tor) a) := by
  have hl : List.Forall₂ ((allow f).Related z) (base :: l.map tor) (base' :: l.map tor') := by
    rw [List.forall₂_cons, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.forall₂_same]
    exact ⟨(allow f).related_of_dx ad_triv_unit hb,
      fun i _ => (allow f).related_of_dx ad_triv_unit (ht i)⟩
  simpa only [List.length_cons, List.length_map, adMap] using (allow f).eval_map hl a

lemma eval_adMap {I : Type*}
    (f : A →+* B) (base : adV A) (tor : I → adV A)
    (base' : adV B) (tor' : I → adV B)
    (hb : ∀ x, base' ((ad B).dx (f x)) = f (base ((ad A).dx x)))
    (ht : ∀ i x, tor' i ((ad B).dx (f x)) = f (tor i ((ad A).dx x)))
    (l : List I) (a : (ad A).Forms) :
    (ad B).eval (base' :: l.map tor') ((adMap f).f a) =
      f ((ad A).eval (base :: l.map tor) a) := by
  simpa using eval_adMap_scale f 1 base tor base' tor' (by simpa) (by simpa) l a

end

def Vertex.active (a : Vertex n) : List (Fin n) := a.rem.sort (· ≤ ·)

@[simp] lemma Vertex.length_active (a : Vertex n) : a.active.length = a.rem.card := by
  simp [Vertex.active]

open Vertex

lemma active_split (a : Vertex n) {i} (hi : i ∈ a.rem) :
    ∃ l r, a.active = l ++ i :: r ∧ (a.endAt i).active = l ++ r ∧
      Cube.sign (asCube a) i = (-1)^l.length := by
  let l := (a.rem.filter (· < i)).sort (· ≤ ·)
  let r := (a.rem.filter (i < ·)).sort (· ≤ ·)
  have hl : ∀ j ∈ l, j < i := by simp [l]
  have hr : ∀ j ∈ r, i < j := by simp [r]
  have hsort (s : Finset (Fin n)) := List.sortedLT_iff_pairwise.mp s.sortedLT_sort
  refine ⟨l,r,(hsort _).eq_of_mem_iff ?_ ?_,(hsort _).eq_of_mem_iff ?_ ?_,?_⟩
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨hsort _,⟨hr,hsort _⟩, fun j hj => ?_⟩
    rw [List.forall_mem_cons]
    exact ⟨hl j hj, fun k hk => (hl j hj).trans (hr k hk)⟩
  · intro j
    rcases lt_trichotomy j i with h|rfl|h
    · simp [l,r,h,h.ne,h.not_gt]
    · simp [hi]
    · simp [l,r,h,h.ne',h.not_gt]
  · rw [List.pairwise_append]
    exact ⟨hsort _,hsort _, fun j hj k hk => (hl j hj).trans (hr k hk)⟩
  · intro j
    rcases lt_trichotomy j i with h|rfl|h
    · simp [rem_endAt,l,r,h,h.ne,h.not_gt]
    · simp [rem_endAt,l,r]
    · simp [rem_endAt,l,r,h,h.ne',h.not_gt]
  · simp [l, Cube.sign, asCube]

lemma active_eval {A : Type} [CommRing A] (tor : Fin n → adV A)
    (a : Vertex n) {i} (hi : i ∈ a.rem) (x : (ad A).Forms) :
    (ad A).eval (tor i :: (a.endAt i).active.map tor) x =
      Cube.sign (asCube a) i • (ad A).eval (a.active.map tor) x := by
  obtain ⟨l,r,ha,hb,hs⟩ := active_split a hi
  rw [ha, hb, List.map_append, List.map_append, List.map_cons, Diff.eval_move, hs]
  simp [zsmul_eq_mul]

namespace Box

variable (B : Box n) (p : Nat.Primes) (s : ℕ)
variable {a : Vertex n}

def Rvec (d : Dir n) : adV (B.R a) :=
  adVector (B.D d).toLinearMap.toAddMonoidHom (B.D d).leibniz

def Ovec (d : Dir n) : adV (B.O p a) := adVector (B.OD p d) (B.OD_mul p d)
def Qvec (d : Dir n) : adV (B.Q p s a) := adVector (B.QD p s d) (B.QD_mul p s d)

@[simp] lemma Rvec_dx (d : Dir n) (x : B.R a) :
    B.Rvec d ((ad _).dx x) = B.D d x := adVector_dx ..

@[simp] lemma Ovec_dx (d : Dir n) (x : B.O p a) :
    B.Ovec p d ((ad _).dx x) = B.OD p d x := adVector_dx ..

@[simp] lemma Qvec_dx (d : Dir n) (x : B.Q p s a) :
    B.Qvec p s d ((ad _).dx x) = B.QD p s d x := adVector_dx ..

def Reval : (ad (B.R a)).Forms →ₗ[B.R a] B.R a :=
  (ad _).eval (B.Rvec none :: a.active.map (fun i => B.Rvec (some i)))

def Rread (j : ℕ) : (ad (B.R a)).Forms →+ ℚ :=
  (B.res j).comp (B.Reval).toAddMonoidHom

lemma Rread_apply (j : ℕ) (x : (ad (B.R a)).Forms) :
    B.Rread j x = B.res j (B.Reval x) := rfl

def Oeval : (ad (B.O p a)).Forms →ₗ[B.O p a] B.O p a :=
  (ad _).eval (B.Ovec p none :: a.active.map (fun i => B.Ovec p (some i)))

def Oread (j : ℕ) : (ad (B.O p a)).Forms →+ ℤ_[p] :=
  (B.Ores p j).comp (B.Oeval p).toAddMonoidHom

lemma Oread_apply (j : ℕ) (x : (ad (B.O p a)).Forms) :
    B.Oread p j x = B.Ores p j (B.Oeval p x) := rfl

def Qeval : (ad (B.Q p s a)).Forms →ₗ[B.Q p s a] B.Q p s a :=
  (ad _).eval (B.Qvec p s none :: a.active.map (fun i => B.Qvec p s (some i)))

def Qread (j : ℕ) : (ad (B.Q p s a)).Forms →+ ZMod (p.val^s) :=
  (B.Qres p s j).comp (B.Qeval p s).toAddMonoidHom

lemma Qread_apply (j : ℕ) (x : (ad (B.Q p s a)).Forms) :
    B.Qread p s j x = B.Qres p s j (B.Qeval p s x) := rfl

lemma Oread_rat (j : ℕ) (x : (ad (B.O p a)).Forms) :
    (B.Oread p j x : ℚ_[p]) =
      B.Rread j ((adMap (B.O p a).subtype).f x) := by
  rw [Oread_apply, coe_Ores, Rread_apply, Reval, Oeval]
  rw [eval_adMap _ (B.Ovec p none) (fun i => B.Ovec p (some i))]
  · rfl
  · simp
  · simp

lemma Qread_red (j : ℕ) (x : (ad (B.O p a)).Forms) :
    B.Qread p s j ((adMap (B.red p s)).f x) =
      PadicInt.toZModPow s (B.Oread p j x) := by
  rw [Qread_apply, Oread_apply, Qeval, Oeval]
  rw [eval_adMap _ (B.Ovec p none) (fun i => B.Ovec p (some i))]
  · rw [Qres_red]
  · simp
  · simp

lemma Qread_phi_iterate (j k : ℕ) (x : (ad (B.Q p s a)).Forms) :
    B.Qread p s (p.val^k*j) ((adMap ((B.Qphi p s)^k)).f x) =
      (p.val^k)^(a.rem.card+1) * B.Qread p s j x := by
  rw [Qread_apply, Qread_apply, Qeval]
  rw [eval_adMap_scale _ (p.val^k : B.Q p s a) (B.Qvec p s none) (fun i => B.Qvec p s (some i))]
  · rw [length_active, ← Nat.cast_pow, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul]
    rw [RingHom.coe_pow, Qres_phi_iterate, nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow]
  · simp [RingHom.coe_pow, QD_phi_iterate]
  · simp [RingHom.coe_pow, QD_phi_iterate]

lemma Qbracket (i k : Dir n) :
    (ad (B.Q p s a)).BracketZero (B.Qvec p s i) (B.Qvec p s k) :=
  .of_dx ad_triv_unit (by simp [QD_comm B p s i k])

def Qbody (j : ℕ) : (ad (B.Q p s a)).Forms →+ ZMod (p.val^s) :=
  (B.Qres p s j).comp
    ((ad _).eval (a.active.map (fun i => B.Qvec p s (some i)))).toAddMonoidHom

lemma Qtor_d (l : List (Fin n)) (j : ℕ) (x : (ad (B.Q p s a)).Forms) :
    B.Qres p s j ((ad _).eval (l.map (fun i => B.Qvec p s (some i)))
      ((ad _).cdga.d x)) = 0 := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, Diff.eval_d_cons, Qvec_dx, map_sub, Qres_torus, ih, sub_zero]
    rw [List.forall_mem_map]
    intros; apply Qbracket

lemma Qread_d (j : ℕ) (x : (ad (B.Q p s a)).Forms) :
    B.Qread p s j ((ad _).cdga.d x) = j * B.Qbody p s j x := by
  rw [Qread_apply, Qeval, Diff.eval_d_cons, Qvec_dx, map_sub, Qres_base, Qtor_d, sub_zero]
  · rfl
  · rw [List.forall_mem_map]
    intros; apply Qbracket

lemma Qread_face {i} (hi : i ∈ a.rem) (j : ℕ) (x : (ad (B.Q p s a)).Forms) :
    B.Qread p s j ((adMap (B.Qface p s (high hi))).f x) =
      B.Qread p s j ((adMap (B.Qface p s (low a i))).f x) +
      Cube.sign (asCube a) i • B.Qbody p s j x := by
  rw [Qread_apply, Qread_apply, Qeval,
    eval_adMap _ (B.Qvec p s none + B.Qvec p s (some i)) (fun k => B.Qvec p s (some k)),
    eval_adMap _ (B.Qvec p s none) (fun k => B.Qvec p s (some k))]
  · rw [Qres_face, Qres_face, Diff.eval_cons_add,
      active_eval (fun k => B.Qvec p s (some k)) a hi, map_add, map_zsmul]
    rfl
  · simp [QD_low]
  · simp [QD_torus]
  · simp [QD_high]
  · simp [QD_torus]

def Qpresheaf : BoxPresheaf n where
  obj a := (ad (B.Q p s a.unop.unop)).cdga.cx
  map f := (adMap (B.Qface p s f.unop.unop)).cx
  map_id a := by
    have e : B.Qface p s (𝟙 a.unop.unop) = RingHom.id _ :=
      RingHom.ext fun _ => Qface_id ..
    rw [unop_id, unop_id, e, adMap_id]; rfl
  map_comp f g := by
    have e : B.Qface p s (f ≫ g).unop.unop =
        (B.Qface p s g.unop.unop).comp (B.Qface p s f.unop.unop) :=
      RingHom.ext fun _ => Qface_comp ..
    rw [e, adMap_comp]; rfl

def Qecho (j : ℕ) : Echo (B.Qpresheaf p s) (ZMod (p.val^s)) j where
  base a q := (B.Qread p s j).comp ((ad (B.Q p s a)).cdga.incl q)
  body a q := (B.Qbody p s j).comp ((ad (B.Q p s a)).cdga.incl q)
  vert _ x := B.Qread_d p s j x.val
  face _ _ hi x := B.Qread_face p s hi j x.val

abbrev Qcx := (cell n).coh (B.Qpresheaf p s)

variable {s}

/-- At precision s=(n+1)r, listen for exponent pʳ. -/
def listen (r : ℕ) (hs : s = (n+1)*r) :
    (B.Qcx p s).H ((n:ℤ)+1) →+ ZMod (p.val^s) :=
  (B.Qcx p s).desc (B.Qecho p s (p.val^r)).total
    (fun _ _ _ _ => map_add ..) (by
      intro x hx
      obtain ⟨y,rfl⟩ := (Cx.bdry_iff rfl x).mp hx
      rw [Echo.total_d, ← Nat.cast_pow, ← pow_mul, Nat.mul_comm, ← hs, ZMod.natCast_self,
        zero_mul])

lemma listen_cl (r : ℕ) (hs : s = (n+1)*r)
    (x : (B.Qcx p s).E ((n:ℤ)+1)) (hx : (B.Qcx p s).Cycle x)
    (h : ∀ a : Vertex n, a ≠ full n → ∀ q, x.val a q = 0) :
    B.listen p r hs ((B.Qcx p s).cl x) =
      (n.factorial : ZMod (p.val^s)) *
        B.Qread p s (p.val^r) (a := full n) (x.val (full n) ((n:ℤ)+1)).val := by
  rw [listen, Cx.desc_cl _ _ _ hx, Echo.total_single _ _ h]; rfl

/-- Cohomology representative concentrated at the full vertex. -/
def QRep (z : (B.Qcx p s).H ((n:ℤ)+1))
    (a : (ad (B.Q p s (full n))).Forms) : Prop :=
  ∃ x : (B.Qcx p s).E ((n:ℤ)+1),
    (B.Qcx p s).Cycle x ∧ (B.Qcx p s).cl x = z ∧
    (∀ b : Vertex n, b ≠ full n → ∀ q, x.val b q = 0) ∧
    (x.val (full n) ((n:ℤ)+1)).val = a

/-- Constant-coefficient reading after including an integral form in
the rational cube; in the formula we'll use also reduction and iteration. -/
def inclReading (a : (ad (B.O p (full n))).Forms) (j : ℕ) : ℚ :=
  B.Rread j ((adMap (B.O p (full n)).subtype).f a)

def finiteImage (a : (ad (B.O p (full n))).Forms) (s k : ℕ) :
    (ad (B.Q p s (full n))).Forms :=
  (adMap (((B.Qphi p s)^k).comp (B.red p s))).f a

theorem detects {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    {I : Type*} [Fintype I] (ι : ℚ_[p] →+* ℂ)
    (coord : M →ₗ[ℤ_[p]] (I → ℚ_[p])) (bc : IsBaseChange ℚ_[p] coord)
    (φ : M → M) (F : Module.End ℂ (I → ℂ))
    (hF : ∀ x, (fun i => ι (coord (φ x) i)) = F (fun i => ι (coord x i)))
    (pull : (s : ℕ) → 0 < s → M →+ (B.Qcx p s).H ((n:ℤ)+1))
    (R : Set ((I → ℂ) × (ℕ → ℂ)))
    (hrep : ∀ z ∈ R,
      ∃ (x : M) (a : (ad (B.O p (full n))).Forms) (c : ℂ), c ≠ 0 ∧
        (fun i => ι (coord x i)) = c • z.1 ∧
        (∀ j, (B.inclReading p a j : ℂ) = c * z.2 j) ∧
        ∀ s hs k, B.QRep p (pull s hs (φ^[k] x)) (B.finiteImage p a s k)) :
    Detects ι (n+1) F (Submodule.span ℂ R) := by
  let d (r : ℕ) :=
    if h : 0 < (n+1)*r then (B.listen p r rfl).comp (pull _ h) else 0
  apply Pulse.detects ι d coord bc φ F hF
    (by exact_mod_cast n.factorial_ne_zero : (n.factorial : ℂ) ≠ 0)
  intro z hz
  obtain ⟨x,a,c,hc,hx,ha,h⟩ := hrep z hz
  refine ⟨x,c,hc,hx,fun k r hr => ?_⟩
  refine ⟨n.factorial * ((p.val^k)^(n+1) * B.Oread p (p.val^r) a), ?_, ?_⟩
  · have hs := Nat.mul_pos (Nat.succ_pos n) hr
    obtain ⟨y,hc,hx,h,ha⟩ := h _ hs k
    simp only [d, dite_eq_left hs, AddMonoidHom.coe_comp, Function.comp_apply]
    rw [← hx, B.listen_cl p _ _ y hc h, ha]
    rw [finiteImage, adMap_comp]
    rw [show p.val^(r+k)=p.val^k*p.val^r from (pow_add _ _ _).trans (mul_comm ..)]
    simp [Qread_phi_iterate, Qread_red]
  · push_cast
    rw [Oread_rat, ← inclReading]
    simp [ha]
    rw [pow_right_comm]
    ring

end Box

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector
