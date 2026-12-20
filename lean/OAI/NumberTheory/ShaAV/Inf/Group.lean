module

public import OAI.NumberTheory.ShaAV.Inf.Product
public import OAI.NumberTheory.ShaAV.AV.Basic

/-!
# Group structure on infinitesimal points

By functoriality the algebraic group laws extend to infinitesimal points over any
augmented algebra, compatibly with algebra maps, reduction and the action on arcs.

-/

@[expose] public section
noncomputable section

namespace SAV.PV.Inf

variable {X : AV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S]

instance : Zero (X.Inf R) := ⟨X.lift 0⟩

instance : Neg (X.Inf R) := ⟨fun p => p.push X.reg_neg⟩

instance : Add (X.Inf R) := ⟨fun p q => (p.pair q).push X.reg_add⟩

private def Models {Z : PV} (t : Z.Inf R) (p : X.Inf R) (f : Z → X) : Prop :=
  ∃ h : Z.Reg X f, p = t.push h

namespace Models

variable {Z : PV} {t : Z.Inf R} {p q : X.Inf R} {f g : Z → X}

private lemma eq (h : Models t p f) (k : Models t q g) (e : ∀ z, f z = g z) : p = q := by
  obtain ⟨hf,rfl⟩ := h
  obtain ⟨hg,rfl⟩ := k
  exact t.push_congr (funext e)

private lemma add (h : Models t p f) (k : Models t q g) :
    Models t (p+q) (fun z => f z + g z) := by
  obtain ⟨hf,rfl⟩ := h
  obtain ⟨hg,rfl⟩ := k
  refine ⟨X.reg_add.comp (hf.pair hg), ?_⟩
  change ((t.push hf).pair (t.push hg)).push X.reg_add = _
  rw [← t.push_pair hf hg]
  exact t.push_push _ _

private lemma neg (h : Models t p f) : Models t (-p) (fun z => -f z) := by
  obtain ⟨hf,rfl⟩ := h
  exact ⟨X.reg_neg.comp hf, t.push_push _ _⟩

private lemma zero : Models t (0 : X.Inf R) (fun _ => 0) :=
  ⟨.const _ _ _, (t.push_const _).symm⟩

private lemma self (p : X.Inf R) : Models p p id :=
  ⟨.id _, p.push_id.symm⟩

private lemma fst {Y : PV} (h : Models t p f) (s : Y.Inf R) :
    Models (t.pair s) p (fun z => f z.1) := by
  obtain ⟨hf,rfl⟩ := h
  refine ⟨hf.comp (Z.reg_fst Y), ?_⟩
  exact (congrArg (fun u => u.push hf) (t.pair_fst s).symm).trans
    ((t.pair s).push_push _ hf)

private lemma snd {Y : PV} (h : Models t p f) (s : Y.Inf R) :
    Models (s.pair t) p (fun z => f z.2) := by
  obtain ⟨hf,rfl⟩ := h
  refine ⟨hf.comp (Y.reg_snd Z), ?_⟩
  exact (congrArg (fun u => u.push hf) (s.pair_snd t).symm).trans
    ((s.pair t).push_push _ hf)

lemma assoc (p q r : X.Inf R) : (p + q) + r = p + (q + r) := by
  have a := ((self p).fst q).fst r
  have b := ((self q).snd p).fst r
  have c := (self r).snd (p.pair q)
  exact ((a.add b).add c).eq (a.add (b.add c)) fun _ => add_assoc _ _ _

lemma comm (p q : X.Inf R) : p + q = q + p := by
  have a := (self p).fst q
  have b := (self q).snd p
  exact (a.add b).eq (b.add a) fun _ => add_comm _ _

lemma right_unit (p : X.Inf R) : p + 0 = p :=
  ((Models.self p).add Models.zero).eq (Models.self p) fun _ => add_zero _

lemma cancel (p : X.Inf R) : -p + p = 0 :=
  ((Models.self p).neg.add (Models.self p)).eq Models.zero fun _ => neg_add_cancel _

end Models

instance : AddCommGroup (X.Inf R) where
  add_assoc := Models.assoc
  add_comm := Models.comm
  add_zero := Models.right_unit
  zero_add p := (Models.comm _ _).trans (Models.right_unit p)
  neg_add_cancel := Models.cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma add_eq (p q : X.Inf R) : p + q = (p.pair q).push X.reg_add := rfl

lemma neg_eq (p : X.Inf R) : -p = p.push X.reg_neg := rfl

@[simp] lemma base_zero : (0 : X.Inf R).base = 0 := rfl
@[simp] lemma base_add (p q : X.Inf R) : (p + q).base = p.base + q.base := rfl

@[simp] lemma lift_zero : (X.lift 0 : X.Inf R) = 0 := rfl

@[simp] lemma lift_add (x y : X) : (X.lift (x+y) : X.Inf R) = X.lift x + X.lift y := by
  rw [add_eq, pair_lift, lift_push]

@[simp] lemma zero_map (f : R →ₐ[ℂ] S) : (0 : X.Inf R).map f = 0 := lift_map _ _

@[simp] lemma add_map (p q : X.Inf R) (f : R →ₐ[ℂ] S) :
    (p + q).map f = p.map f + q.map f := by
  rw [add_eq, ← map_push, pair_map, add_eq]

/-- Residual point. -/
def _root_.SAV.AV.infBase (X : AV) (R : Type*) [CommRing R] [Algebra ℂ R] [Aug R] :
    X.Inf R →+ X :=
  ⟨⟨base, base_zero⟩, base_add⟩

/-- Constant point. -/
def _root_.SAV.AV.infLift (X : AV) (R : Type*) [CommRing R] [Algebra ℂ R] [Aug R] :
    X →+ X.Inf R :=
  ⟨⟨X.lift, lift_zero⟩, lift_add⟩

/-- Apply an algebra map. -/
def _root_.SAV.AV.infMap (X : AV) (f : R →ₐ[ℂ] S) : X.Inf R →+ X.Inf S :=
  ⟨⟨fun p => p.map f, zero_map f⟩, fun p q => add_map p q f⟩

@[simp] lemma infBase_apply (p : X.Inf R) : X.infBase R p = p.base := rfl

@[simp] lemma infLift_apply (x : X) : X.infLift R x = X.lift x := rfl

@[simp] lemma infMap_apply (f : R →ₐ[ℂ] S) (p : X.Inf R) :
    X.infMap f p = p.map f := rfl

@[simp] lemma base_neg (p : X.Inf R) :
    (-p).base = -p.base :=
  map_neg (X.infBase R) p

@[simp] lemma lift_neg (p : X) :
    (X.lift (-p) : X.Inf R) = -X.lift p :=
  map_neg (X.infLift R) p

@[simp] lemma neg_map (p : X.Inf R) (f : R →ₐ[ℂ] S) :
    (-p).map f = -p.map f :=
  map_neg (X.infMap f) p

@[simp] lemma base_sub (p q : X.Inf R) :
    (p - q).base = p.base - q.base :=
  map_sub (X.infBase R) p q

@[simp] lemma lift_sub (p q : X) :
    (X.lift (p - q) : X.Inf R) = X.lift p - X.lift q :=
  map_sub (X.infLift R) p q

@[simp] lemma sub_map (p q : X.Inf R) (f : R →ₐ[ℂ] S) :
    (p - q).map f = p.map f - q.map f :=
  map_sub (X.infMap f) p q

@[simp] lemma base_nsmul (n : ℕ) (p : X.Inf R) :
    (n • p).base = n • p.base :=
  map_nsmul (X.infBase R) n p

@[simp] lemma lift_nsmul (n : ℕ) (p : X) :
    (X.lift (n • p) : X.Inf R) = n • X.lift p :=
  map_nsmul (X.infLift R) n p

@[simp] lemma nsmul_map (n : ℕ) (p : X.Inf R) (f : R →ₐ[ℂ] S) :
    (n • p).map f = n • p.map f :=
  map_nsmul (X.infMap f) n p

@[simp] lemma base_zsmul (n : ℤ) (p : X.Inf R) :
    (n • p).base = n • p.base :=
  map_zsmul (X.infBase R) n p

@[simp] lemma lift_zsmul (n : ℤ) (p : X) :
    (X.lift (n • p) : X.Inf R) = n • X.lift p :=
  map_zsmul (X.infLift R) n p

@[simp] lemma zsmul_map (n : ℤ) (p : X.Inf R) (f : R →ₐ[ℂ] S) :
    (n • p).map f = n • p.map f :=
  map_zsmul (X.infMap f) n p

variable {Z : PV}

lemma push_add (p : Z.Inf R) {f g : Z → X}
    (hf : Z.Reg X f) (hg : Z.Reg X g) :
    p.push (X.reg_add.comp (hf.pair hg)) = p.push hf + p.push hg := by
  rw [add_eq, ← push_pair, push_push]

lemma push_neg (p : Z.Inf R) {f : Z → X} (hf : Z.Reg X f) :
    p.push (X.reg_neg.comp hf) = -(p.push hf) := by rw [neg_eq, push_push]

private lemma models_nsmul (p : Z.Inf R) {f : Z → X} (hf : Z.Reg X f)
    (m : ℕ) : Models p (m • p.push hf) (fun z => m • f z) := by
  induction m with
  | zero =>
    simp_rw [zero_smul]
    exact Models.zero
  | succ m ih =>
    simp_rw [succ_nsmul]
    exact ih.add ⟨hf, rfl⟩

lemma push_nsmul (p : Z.Inf R) {f : Z → X} (hf : Z.Reg X f)
    (n : ℕ) (h : Z.Reg X (fun z => n • f z)) :
    p.push h = n • p.push hf :=
  ((models_nsmul p hf n).eq ⟨h,rfl⟩ fun _ => rfl).symm

lemma push_zsmul (p : Z.Inf R) {f : Z → X} (hf : Z.Reg X f)
    (n : ℤ) (h : Z.Reg X (fun z => n • f z)) :
    p.push h = n • p.push hf := by
  have hm (n : ℤ) : Models p (n • p.push hf) (fun z => n • f z) := by
    cases n with
    | ofNat n => simpa using models_nsmul p hf n
    | negSucc n => simpa using (models_nsmul p hf (n+1)).neg
  exact ((hm n).eq ⟨h,rfl⟩ fun _ => rfl).symm

lemma lift_add_eval (p : X.Inf R) (x : X) {f : X → ℂ}
    (hf : X.RegAt (x + p.base) f) :
    (X.lift x + p).eval f = p.eval (fun y => f (x+y)) := by
  have h := p.push_add (.const _ _ x) (.id _)
  rw [push_const, push_id] at h
  rw [← h]
  exact p.push_eval _ hf

lemma add_lift_eval (p : X.Inf R) (x : X) {f : X → ℂ}
    (hf : X.RegAt (p.base + x) f) :
    (p + X.lift x).eval f = p.eval (fun y => f (y+x)) := by
  have h := p.push_add (.id _) (.const _ _ x)
  rw [push_const, push_id] at h
  rw [← h]
  exact p.push_eval _ hf

lemma add_eval (p q : X.Inf R) {f : X → ℂ} (hf : X.RegAt (p.base + q.base) f) :
    (p + q).eval f = (p.pair q).eval (fun z => f (z.1 + z.2)) :=
  (p.pair q).push_eval X.reg_add hf

end SAV.PV.Inf
