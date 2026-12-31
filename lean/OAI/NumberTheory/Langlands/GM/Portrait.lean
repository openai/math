module

public import OAI.NumberTheory.Langlands.GM.Certificate

/-!
# A representative in tensor coordinates
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open Module LocalWD IsNilpotent LieTheory.Langlands.IsNilpotent

variable [PeriodRings] [LocalWDData]
  {p : ℕ} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : Type} [Fintype n] [DecidableEq n]
  {J : Subgroup (Gl n (QpBar p))}
  {S : Type} [CommRing S] [Algebra (QpBar p) S]

/-- An accepted convention, including choice of frames realizing the WD
functor. -/
structure Convention (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] where
  S : Type
  [ring : CommRing S]
  [algebra : Algebra (QpBar p) S]
  C : Comparison (QpBar p) (AbsGal K) (LocalWeil K) S
  valid : Valid C
  compat : C.Compatible (Local.extract K p) FRep.LocalGeometric

attribute [instance] Convention.ring Convention.algebra

def Valid.convention {C : Comparison (QpBar p) (AbsGal K) (LocalWeil K) S}
    (h : Valid C) : Convention K p where
  S := S
  C := C
  valid := h
  compat := h.compat

/-- Rational representative. See API below. -/
structure Portrait (v : Convention K p) (B : Subfield (QpBar p)) (q : AbsGal K →* J) where
  works : Works v.C q
  geometric {X : FRep (QpBar p) J} (hx : X.Algebraic) : (X.comp q).LocalGeometric
  c : Coordinates v.C q
  good : c.Good works B

variable {B : Subfield (QpBar p)} {q : AbsGal K →* J}

theorem At.portrait (h : At B q) (v : Convention K p) :
    Nonempty (Portrait v B q) := by
  obtain ⟨e,c,g⟩ := h.hasGood v.valid
  exact ⟨⟨e,fun hx => h.geometric _ hx, c,g⟩⟩

namespace Portrait

variable {v : Convention K p} (P : Portrait v B q)

variable {X Y : FRep (QpBar p) J} (hx : X.Algebraic) (hy : Y.Algebraic)
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (b : Basis ι (QpBar p) X)

def frame : v.C.Frame (X.comp q) (X.comp q).localWD :=
  v.compat.frame (P.geometric hx)

/-- Identification of vector spaces, tensor as per `P.c`. -/
def iso := P.c.iso hx (P.frame hx)

theorem natural (f : X.Hom Y) (x : (X.comp q).localWD) :
    P.iso hy ((X.comp q).localWDMap (f.restrict q) x) = f (P.iso hx x) := by
  have r : (X.comp q).localWDMap (f.restrict q) =
      (P.frame hx).map (P.frame hy) (f.restrict q) :=
    v.compat.map_eq _ _ _
  rw [r]
  exact P.c.natural hx hy ..

/-- Transporting a basis of X. -/
def basis := b.map (P.iso hx).symm

def r := P.c.r P.works

def curve (t) := P.c.read P.works (.inr t)

def N := mon _ (P.basis (taut_algebraic J) (Pi.basisFun ..))

theorem nilpotent : IsNilpotent P.N :=
  mon_nil ..

theorem exp_curve (t) : exp (t • P.N) = (P.curve t).val.val :=
  P.c.taut_exp P.works (P.frame _) t

theorem exp_mem (t) : (P.curve t).val ∈ idComp (QpBar p) J :=
  P.c.exp_mem P.works t

theorem component (w) :
    (P.r w).val * (q (LocalWeil.toGalois K w)).val⁻¹ ∈ idComp (QpBar p) J := by
  rw [← v.valid.eq]
  exact P.c.read_component P.works (.inl w)

theorem over_w (w) : Over B (P.r w).val :=
  P.good.1 w

theorem over_N : ∀ i j, P.N i j ∈ B := by
  rw [← exp_over P.nilpotent]
  have h := P.exp_curve 1
  rw [one_smul] at h
  erw [h]
  exact P.good.2

theorem eval_w (w) :
    (X.comp q).localWD.r.toMatrix (P.basis hx b) w = X.toMatrix b (P.r w) :=
  P.c.eval_weil P.works hx (P.frame hx) b w

theorem eval_exp (t) :
    exp (t • mon _ (P.basis hx b)) = X.toMatrix b (P.curve t) :=
  P.c.eval_exp P.works hx (P.frame hx) b t

theorem displays (hb : Realizes B X b)
    {E : Type} [Field E] [CharZero E] (f : E →+* QpBar p)
    (hf : (B : Set (QpBar p)) ⊆ Set.range f) :
    ∃ D b₀, Displays f D b₀ (X.comp q).localWD (P.basis hx b) :=
  P.good.displays hx (P.frame hx) b hb f hf

omit [PeriodRings] [LocalWDData] in
private theorem exp_conj {k : Type} [Field k] [CharZero k] {x y : M n k}
    (hx : IsNilpotent x) (hy : IsNilpotent y) (a : Gl n k)
    (h : exp y = a.val * exp x * (a⁻¹).val) :
    y = a.val * x * (a⁻¹).val := by
  let u : M n k →+* M n k :=
    { toFun := fun x => a.val * x * (a⁻¹).val
      map_zero' := by simp
      map_one' := by simp
      map_add' := by intros; rw [mul_add,add_mul]
      map_mul' := by intros; simp [mul_assoc] }
  exact exp_inj hy (hx.map u) (h.trans (hx.map_exp u))

/-- The tautological pair is in the stated connected orbit, for any tensor
coordinates (and even reading at any frame). -/
theorem orbit (d : Coordinates v.C q) {D}
    (T : v.C.Frame ((taut J).comp q) D) :
    ∃ a ∈ idComp (QpBar p) J,
      (∀ w, D.r.toMatrix (d.tautBasis T) w =
        a.val * (P.r w).val.val * (a⁻¹).val) ∧
      mon D (d.tautBasis T) = a.val * P.N * (a⁻¹).val := by
  obtain ⟨g,hg,h⟩ := P.c.conjugate d P.works
  refine ⟨g.val,hg,fun w =>
    (d.taut_weil P.works T w).trans
      (congrArg (fun x : J => x.val.val) (h (.inl w))),?_⟩
  have h₁ := d.taut_exp P.works T 1
  have h₂ := P.exp_curve 1
  rw [one_smul] at h₁ h₂
  refine exp_conj P.nilpotent (mon_nil ..) _ ?_
  erw [h₁,h₂]
  exact congrArg (fun x : J => x.val.val) (h (.inr 1))

end Portrait
end OAI.NumberTheory.Langlands.GM
