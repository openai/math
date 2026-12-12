module

public import OAI.NumberTheory.Transcendence.GeometricPeriods.Core.Bases
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem

/-!
# Multi-embedding folios on an affine base

Compare and credit OAI.NumberTheory.Transcendence.PeriodSystems, especially the marking and level constructions.
Similar frame conventions, here indexed on all complex embeddings
and probing on the smooth affine NF models themselves (with specified
marking lifts along `Course` to handle re-marking). Include ℓ-adic paths
between different embeddings, as well as de Rham atlas data compatible
with all the embeddings. Build directly on MarkedSystems rails and panels;
reuse/adapt the API patterns and proofs (including the use of pointwise
projection lemmas to prove pullback identities).

**Performance warning.** Use pull projection lemmas, not definitional
equalities alone, especially for `X.pull (.id _)`. In kernel
defeq comparisons of fields via the same projection, trying to compare
the entire objects first can lead to a huge mismatch (notably comparing
transport along étale paths). In development consider fairly low
heartbeat limits on new code.
-/

noncomputable section

open Matrix AlgebraicGeometry
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

namespace OAI.NumberTheory.Transcendence.GeometricPeriods

@[expose] public section

variable (H : Hall)

/-- A comparison frame on each side, de Rham → Betti. -/
abbrev Leafbook (n : Type) [DecidableEq n] [Fintype n] := Scan H (GL n ℂ)

/-- As complex point on the affine scheme. -/
abbrev speck {i : Side} (s : (turn H i).Mark) :=
  Sp.pt (see H i s)

/-- Étale paths, including across sides. -/
abbrev Hop {i j : Side} (s : (turn H i).Mark) (t : (turn H j).Mark) :=
  OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath (speck H s) (speck H t)

variable {H} {J K : Hall}

theorem Course.lift_eq (f : Course J H) {i : Side} {s t : (turn J i).Mark}
    (e : (turn J i).loc s = (turn J i).loc t) :
    (turn H i).loc (f.lift i s) = (turn H i).loc (f.lift i t) :=
  (f.pass i).overlaps e

theorem Course.same_loc {f g : Course J H} (h : f.toHom = g.toHom)
    (i : Side) (s : (turn J i).Mark) :
    (turn H i).loc (f.lift i s) = (turn H i).loc (g.lift i s) := by
  rw [f.projects, g.projects, h]

theorem Course.speck (f : Course J H) {i : Side} (s : (turn J i).Mark) :
    f.spec.pt (speck J s) = speck H (f.lift i s) :=
  (f.pass i).seatOfEq (f.projects i s).symm

namespace Hop

open OAI.NumberTheory.Transcendence.IteratedPeriods

variable {i j k : Side} {s : (turn K i).Mark} {t : (turn K j).Mark} {u : (turn K k).Mark}

def push (f : Course K J) : Hop K s t → Hop J (f.lift i s) (f.lift j t) :=
  OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath f.spec (f.speck _) (f.speck _)

theorem push_trans (f : Course K J) (a : Hop K s t) (b : Hop K t u) :
    push f (a.trans b) = (push f a).trans (push f b) :=
  OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath_trans ..

theorem push_id (a : Hop K s t) : push (.id K) a = a :=
  mapEtalePath_id_of_eq _ (Sp.map_id ..) _ _ _

theorem push_comp (f : Course J H) (g : Course K J) (a : Hop K s t) :
    push (f.comp g) a = push f (push g a) :=
  (mapEtalePath_comp_of_eq _ _ _ (Sp.map_comp ..) _ _ _ _ _ _ _).symm

end Hop

/-- Raw structure on the realizations.
See `Valid`, `Sound`, and further conditions for intended properties. -/
@[ext]
structure Folio (H : Hall) (n : Type) [DecidableEq n] [Fintype n] where
  fiber' : Scan H (Groups.MHS n)
  shift' (i : Side) (s t : (turn H i).Mark) (e : (turn H i).loc s = (turn H i).loc t) : GL n ℚ
  tr (p : ℕ) [Fact p.Prime] {i j : Side} (s : (turn H i).Mark) (t : (turn H j).Mark) :
    Hop H s t → GL n ℚ_[p]
  is_rail (p : ℕ) [Fact p.Prime] (i : Side) :
    ∃ R : HodgeSystem p (turn H i) n, R.fiber = fiber' i ∧ R.shift = shift' i ∧ R.tr = tr p
  /-- Raw de Rham frames in atlas on pullback, compatible across embeddings.
  Think P = comparison in horizontal Betti coordinates, from algebraic de Rham coordinates. -/
  Page {J : Hall} (f : Course J H) : Leafbook J n → Prop
  page_shift {J : Hall} {f : Course J H} {P} (h : Page f P)
      (i : Side) (s t : (turn J i).Mark) (e : (turn J i).loc s = (turn J i).loc t) :
    P i t = GeneralLinearGroup.map (algebraMap ℚ ℂ)
      (shift' i _ _ (f.lift_eq e)) * P i s

namespace Folio

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable (X : Folio H n)
variable (p : ℕ) [Fact p.Prime] (i : Side)

def rail' : HodgeSystem p (turn H i) n where
  fiber := X.fiber' i
  shift := X.shift' i
  tr := X.tr p
  weight := by
    obtain ⟨R, hf, hs, ht⟩ := X.is_rail p i
    rw [← hf]
    exact R.weight
  morph := by
    obtain ⟨R, hf, hs, ht⟩ := X.is_rail p i
    rw [← hf, ← hs]
    exact R.morph
  continuous_tr := by
    obtain ⟨R, hf, hs, ht⟩ := X.is_rail p i
    rw [← ht]
    exact R.continuous_tr
  tr_trans := by
    obtain ⟨R, hf, hs, ht⟩ := X.is_rail p i
    rw [← ht]
    exact R.tr_trans
  tr_sail := by
    obtain ⟨R, hf, hs, ht⟩ := X.is_rail p i
    rw [← ht]
    exact R.tr_sail
  tr_dock := by
    obtain ⟨R, hf, hs, ht⟩ := X.is_rail p i
    rw [← ht, ← hs]
    exact R.tr_dock

@[simp] theorem rail'_fiber : (X.rail' p i).fiber = X.fiber' i := rfl
@[simp] theorem rail'_shift : (X.rail' p i).shift = X.shift' i := rfl
@[simp] theorem rail'_tr : (X.rail' p i).tr = X.tr p := rfl

def fiber : H.Mark → Groups.MHS n := X.fiber' none

def shift (s t : H.Mark) (e : H.loc s = H.loc t) : GL n ℚ := X.shift' none s t e

def rail : HodgeSystem p H n := X.rail' p none

@[simp] theorem rail_fiber : (X.rail p).fiber = X.fiber := rfl
@[simp] theorem rail_shift : (X.rail p).shift = X.shift := rfl

variable (f : Course J H) (g : Course K J)

def pull : Folio J n where
  fiber' := onCourse f X.fiber'
  shift' i _ _ e := X.shift' i _ _ (f.lift_eq e)
  tr q _ {_ _} _ _ r := X.tr q _ _ (Hop.push f r)
  is_rail q _ i := ⟨(X.rail' q i).pull (f.pass i), rfl, rfl, rfl⟩
  Page l := X.Page (f.comp l)
  page_shift {_ g _} h := X.page_shift (f := f.comp g) h

theorem pull_rail' : (X.pull f).rail' p i = (X.rail' p i).pull (f.pass i) := rfl
theorem pull_rail : (X.pull f).rail p = (X.rail p).pull f.here := rfl

@[simp] theorem pull_fiber' (s) : (X.pull f).fiber' i s = X.fiber' i (f.lift i s) := rfl

@[simp] theorem pull_fiber (s) : (X.pull f).fiber s = X.fiber (f.here.lift s) := rfl

@[simp] theorem pull_shift' (s t e) :
    (X.pull f).shift' i s t e =
      X.shift' i (f.lift i s) (f.lift i t) (f.lift_eq e) := rfl

@[simp] theorem pull_tr {i j} (s : (turn J i).Mark) (t : (turn J j).Mark) (r) :
    (X.pull f).tr p s t r = X.tr p _ _ (Hop.push f r) := rfl

@[simp] theorem pull_Page : (X.pull f).Page g = X.Page (f.comp g) := rfl

@[simp] theorem pull_id : X.pull (.id H) = X := by
  apply Folio.ext
  · funext i s
    exact X.pull_fiber' i (.id H) s
  · funext i s t e
    exact X.pull_shift' i (.id H) s t e
  · funext p _ i j s t r
    rw [pull_tr, Hop.push_id]; rfl
  · funext J f
    exact X.pull_Page (.id H) f

theorem pull_comp : X.pull (f.comp g) = (X.pull f).pull g := by
  apply Folio.ext
  · rfl
  · rfl
  · funext p _ i j s t r
    rw [pull_tr, Hop.push_comp]; rfl
  · rfl

/-- Re-mark a book (pointwise). -/
def slide {f g : Course J H} (h : f.toHom = g.toHom) (P : Leafbook J n) :
    Leafbook J n :=
  fun i s => GeneralLinearGroup.map (algebraMap ℚ ℂ)
    (X.shift' i _ _ (Course.same_loc h i s)) * P i s

/-- Formal coherence conditions: path functoriality, and atlas. -/
structure Valid : Prop where
  tr_trans (p : ℕ) [Fact p.Prime] {i j k : Side} (s : (turn H i).Mark)
      (t : (turn H j).Mark) (u : (turn H k).Mark)
      (a : Hop H s t) (b : Hop H t u) :
    X.tr p s u (a.trans b) = X.tr p t u b * X.tr p s t a
  on_course {J K : Hall} {f : Course J H} {P} (h : X.Page f P) (g : Course K J) :
    X.Page (f.comp g) (onCourse g P)
  slide {J : Hall} {f g : Course J H} {P} (h : X.Page f P) (e : f.toHom = g.toHom) :
    X.Page g (X.slide e P)
  regular {J : Hall} {f : Course J H} {P Q} (h : X.Page f P) (k : X.Page f Q) :
    Unified J (fun i s => ((P i s)⁻¹ * Q i s).val)
  local_chart {J : Hall} (f : Course J H) :
    Locally J fun g => ∃ P, X.Page (f.comp g) P

/-- All transports are integral in these coordinates (including between different sides). -/
def Integral : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {i j : Side} (s : (turn H i).Mark)
    (t : (turn H j).Mark) (a : Hop H s t),
      ∃ M : GL n ℤ_[p], GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) M = X.tr p s t a

def ModFour (T : GL n ℚ_[2]) : Prop :=
  ∃ M : GL n ℤ_[2], GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) M = T ∧
    GeneralLinearGroup.map (PadicInt.toZModPow 2) M = 1

/-- Level four: dyadic arithmetic monodromy trivial on the lattice mod 4.
Say it at every mark, including across all embeddings. -/
def Level : Prop :=
  ∀ (i : Side) (s : (turn H i).Mark) (a : Hop H s s), ModFour (X.tr 2 s s a)

theorem Integral.pull {X : Folio H n} (h : X.Integral) (f : Course J H) :
    (X.pull f).Integral := fun p _ {_ _} _ _ a => h p _ _ (Hop.push f a)

theorem Level.pull {X : Folio H n} (h : X.Level) (f : Course J H) :
    (X.pull f).Level := fun i _ a => h i _ (Hop.push f a)

/-- All algebraic frames over the model on a single side: compatible with shifts
and transition against raw frames regular (also after pullback). -/
structure Framed (P : (turn H i).Mark → GL n ℂ) : Prop where
  change (s t : (turn H i).Mark) (e : (turn H i).loc s = (turn H i).loc t) :
    P t = GeneralLinearGroup.map (algebraMap ℚ ℂ) (X.shift' i s t e) * P s
  regular {J : Hall} {f : Course J H} {Q} (h : X.Page f Q) :
    Visible J i (fun s => ((Q i s)⁻¹ * P (f.lift i s)).val)

abbrev Frame (P : H.Mark → GL n ℂ) : Prop := X.Framed none P

variable {X i}

def Framed.panel {P} (h : X.Framed i P) (p : ℕ) [Fact p.Prime] :
    Panel p (turn H i) n where
  toHodgeSystem := X.rail' p i
  P := P
  P_eq := h.change

def Framed.here {P} (h : X.Frame P) (p : ℕ) [Fact p.Prime] :
    Panel p H n :=
  h.panel p

def Page.panel {f : Course J H} {P} (h : X.Page f P) (p : ℕ) [Fact p.Prime] (i : Side) :
    Panel p (turn J i) n where
  toHodgeSystem := (X.pull f).rail' p i
  P := P i
  P_eq := X.page_shift h i

def Page.here {f : Course J H} {P} (h : X.Page f P) (p : ℕ) [Fact p.Prime] :
    Panel p J n :=
  h.panel p none

theorem Framed.pull {P} (h : X.Framed i P) (f : Course J H) :
    (X.pull f).Framed i (fun s => P (f.lift i s)) where
  change _ _ e := h.change _ _ (f.lift_eq e)
  regular k := h.regular k

theorem Framed.panel_pull {P} (h : X.Framed i P) (f : Course J H) :
    (h.pull f).panel p = (h.panel p).pull (f.pass i) := rfl

theorem Valid.framed (v : X.Valid) {f : Course J H} {P} (h : X.Page f P) (i : Side) :
    (X.pull f).Framed i (P i) where
  change := X.page_shift h i
  regular {_ g _} k := (v.regular k (v.on_course h g)).visible i

theorem Valid.pull (v : X.Valid) (f : Course J H) : (X.pull f).Valid where
  tr_trans _ _ {_ _ _} _ _ _ a b := by
    rw [pull_tr, pull_tr, pull_tr, Hop.push_trans, v.tr_trans]
  on_course h g := v.on_course h g
  slide {_ _ g _} h e := v.slide (g := f.comp g) h (congrArg (f.toHom.comp ·) e)
  regular h k := v.regular h k
  local_chart g := v.local_chart (f.comp g)

/-- Soundness on raw pages (all embeddings, all probes). -/
def Sound (X : Folio H n) : Prop :=
  ∀ {J : Hall} {f : Course J H} {P} (h : X.Page f P) (p : ℕ) [Fact p.Prime] (i : Side),
    (h.panel p i).Sound

variable (Y : Folio H m)

/-- Map in de Rham coordinates. -/
def mapped (B : Matrix m n ℚ) (P : GL n ℂ) (Q : GL m ℂ) : Matrix m n ℂ :=
  (Q⁻¹).val * (B.map (algebraMap ℚ ℂ) * P.val)

/-- Multi-realization morphism.
Betti matrices constant per side; respect transport and mixed Hodge structures;
given on pairs of pages by a single regular matrix. -/
@[ext]
structure Map (X : Folio H n) (Y : Folio H m) where
  matrix (i : Side) : Matrix m n ℚ
  ar (p : ℕ) [Fact p.Prime] {i j : Side} (s : (turn H i).Mark)
      (t : (turn H j).Mark) (a : Hop H s t) :
    (Y.tr p s t a).val * (matrix i).map (algebraMap ℚ ℚ_[p]) =
      (matrix j).map (algebraMap ℚ ℚ_[p]) * (X.tr p s t a).val
  morph (i : Side) (s : (turn H i).Mark) :
    (X.fiber' i s).IsHom (Y.fiber' i s) ((matrix i).map (algebraMap ℚ ℂ))
  regular {J : Hall} {f : Course J H} {P Q} (h : X.Page f P) (k : Y.Page f Q) :
    Unified J (fun i s => mapped (matrix i) (P i s) (Q i s))

def HodgeAt (X : Folio H n) (Y : Folio H m) (i : Side) (B : Matrix m n ℚ) : Prop :=
  ∀ s, (X.fiber' i s).IsHom (Y.fiber' i s) (B.map (algebraMap ℚ ℂ))

def Hodge (X : Folio H n) (Y : Folio H m) (B : Matrix m n ℚ) : Prop :=
  ∀ s, (X.fiber s).IsHom (Y.fiber s) (B.map (algebraMap ℚ ℂ))

namespace Map

variable {Y} (φ : Map X Y)

def β : Matrix m n ℚ := φ.matrix none

theorem hodgeAt (i : Side) : X.HodgeAt Y i (φ.matrix i) := φ.morph i

theorem hodge : X.Hodge Y φ.β := φ.hodgeAt none

def rail' (p : ℕ) [Fact p.Prime] (i : Side) :
    HodgeSystem.Map (X.rail' p i) (Y.rail' p i) where
  β := φ.matrix i
  ar := φ.ar p
  morph := φ.morph i

def rail (p : ℕ) [Fact p.Prime] :
    HodgeSystem.Map (X.rail p) (Y.rail p) := φ.rail' p none

def pull (f : Course J H) : Map (X.pull f) (Y.pull f) where
  matrix := φ.matrix
  ar p _ {_ _} _ _ a := φ.ar p _ _ (Hop.push f a)
  morph i _ := φ.morph i _
  regular h k := φ.regular h k

@[simp] theorem matrix_pull (f : Course J H) : (φ.pull f).matrix = φ.matrix := rfl
@[simp] theorem β_pull (f : Course J H) : (φ.pull f).β = φ.β := rfl

/-- Split injection of lattices (splitting need not respect structures). -/
def Mono : Prop :=
  ∀ i, ∃ (A : Matrix m n ℤ) (L : Matrix n m ℤ),
    A.map (algebraMap ℤ ℚ) = φ.matrix i ∧ L * A = 1

/-- Split surjection of lattices. -/
def Epi : Prop :=
  ∀ i, ∃ (A : Matrix m n ℤ) (R : Matrix n m ℤ),
    A.map (algebraMap ℤ ℚ) = φ.matrix i ∧ A * R = 1

variable {φ}

theorem Mono.pull (h : φ.Mono) (f : Course J H) : (φ.pull f).Mono := h

theorem Epi.pull (h : φ.Epi) (f : Course J H) : (φ.pull f).Epi := h

end Map

/-- Generic Mumford–Tate group, modeled as group generated by all fiber groups.
Compare OAI.NumberTheory.Transcendence.PeriodSystems.MarkedBettiData.supMumfordTateGroup. -/
def mt' (X : Folio H n) (i : Side) : Subgroup (GL n ℂ) :=
  ⨆ s, (X.fiber' i s).mt

def mt (X : Folio H n) : Subgroup (GL n ℂ) :=
  ⨆ s, (X.fiber s).mt

theorem fiber'_le_mt' (X : Folio H n) (i : Side) (s) :
    (X.fiber' i s).mt ≤ X.mt' i :=
  le_iSup (fun t => (X.fiber' i t).mt) s

theorem fiber_le_mt (X : Folio H n) (s) :
    (X.fiber s).mt ≤ X.mt :=
  X.fiber'_le_mt' none s

/-! ## Atlas API -/

variable {Y}

theorem pull_mt'_le (X : Folio H n) (i : Side) (f : Course J H) :
    (X.pull f).mt' i ≤ X.mt' i :=
  iSup_le fun _ => X.fiber'_le_mt' i _

theorem pull_mt_le (X : Folio H n) (f : Course J H) :
    (X.pull f).mt ≤ X.mt :=
  X.pull_mt'_le none f

@[simp] theorem Framed.panel_toRail {P} (h : X.Framed i P) :
    (h.panel p).toHodgeSystem = X.rail' p i := rfl
@[simp] theorem Framed.panel_P {P} (h : X.Framed i P) :
    (h.panel p).P = P := rfl
@[simp] theorem Framed.here_toRail {P} (h : X.Frame P) :
    (h.here p).toHodgeSystem = X.rail p := rfl
@[simp] theorem Framed.here_P {P} (h : X.Frame P) :
    (h.here p).P = P := rfl

variable {f g}

@[simp] theorem Page.panel_toRail {P} (h : X.Page f P) (i : Side) :
    (h.panel p i).toHodgeSystem = (X.pull f).rail' p i := rfl
@[simp] theorem Page.panel_P {P} (h : X.Page f P) (i : Side) :
    (h.panel p i).P = P i := rfl
@[simp] theorem Page.here_toRail {P} (h : X.Page f P) :
    (h.here p).toHodgeSystem = (X.pull f).rail p := rfl
@[simp] theorem Page.here_P {P} (h : X.Page f P) :
    (h.here p).P = P none := rfl

theorem Valid.framed_id (v : X.Valid) {P} (h : X.Page (.id H) P) (i : Side) :
    X.Framed i (P i) := by
  simpa only [pull_id] using v.framed h i

theorem Valid.local_page (v : X.Valid) : Locally H fun f => ∃ P, X.Page f P := by
  simpa only [Course.id_comp] using v.local_chart (.id H)

theorem Sound.pull (w : X.Sound) (f : Course J H) : (X.pull f).Sound := by
  intro K g P h p _ i
  have k : X.Page (f.comp g) P := h
  have e : h.panel p i = k.panel p i := Panel.ext
    (by rw [Page.panel_toRail, Page.panel_toRail, pull_comp])
    (by rw [Page.panel_P, Page.panel_P])
  rw [e]
  exact w k p i

theorem framed_change [Tin] (v : X.Valid) {P Q}
    (h : X.Framed i P) (k : X.Framed i Q) :
    Visible H i (fun s => ((Q s)⁻¹ * P s).val) := by
  refine Visible.of_local ?_ (v.local_page.mono ?_)
  · intro s t e
    rw [h.change s t e, k.change s t e, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · rintro J f ⟨R, r⟩
    exact ((k.regular r).gl_inv.mul (h.regular r)).congr (fun s => by
      rw [← Units.val_mul, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left])

theorem Framed.rebase {P} (h : X.Framed i P)
    (A : GL n H.A) :
    X.Framed i (fun s => P s * GeneralLinearGroup.map (see H i s) A) where
  change s t e := by rw [h.change s t e, mul_assoc, (see_eq_iff ..).mpr e]
  regular {J f _} k := by
    have v : Visible H i (fun s => (GeneralLinearGroup.map (see H i s) A).val) :=
      ⟨A.val, fun _ => rfl⟩
    exact ((h.regular k).mul (v.pull i f)).congr fun _ => by
      rw [← Units.val_mul, mul_assoc]

/-- To belong to the algebraic frame atlas: check marking compatibility
and the condition on any principal covering. -/
theorem framed_of_local [Tin] (v : X.Valid) {P : (turn H i).Mark → GL n ℂ}
    (change : ∀ s t (e : (turn H i).loc s = (turn H i).loc t),
      P t = GeneralLinearGroup.map (algebraMap ℚ ℂ) (X.shift' i s t e) * P s)
    (h : Locally H fun f => (X.pull f).Framed i (fun s => P (f.lift i s))) :
    X.Framed i P where
  change := change
  regular {J f Q} k := by
    refine Visible.of_local ?_ ((h.along f).mono ?_)
    · intro s t e
      rw [change _ _ (f.lift_eq e), X.page_shift k i s t e, _root_.mul_inv_rev,
        mul_assoc, inv_mul_cancel_left]
    · rintro L g ⟨K, b, -, hb, c, e⟩
      have r := v.slide (v.on_course k g) e.symm
      refine (hb.regular (f := c) r).congr fun s => ?_
      change (((X.slide e.symm _ i s)⁻¹ * P ((b.comp c).lift i s))).val = _
      rw [change _ _ (Course.same_loc e.symm i s),
        slide, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      rfl

theorem mul_mapped (B : Matrix m n ℚ) (P : GL n ℂ) (Q : GL m ℂ) :
    Q.val * mapped B P Q = B.map (algebraMap ℚ ℂ) * P.val := by
  rw [mapped, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.one_mul]

theorem mapped_mul (B : Matrix m n ℚ) (P P' : GL n ℂ) (Q Q' : GL m ℂ) :
    (Q'⁻¹).val * (mapped B P Q * P'.val) = mapped B (P * P') (Q * Q') := by
  simp only [mapped, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

theorem mapped_change (B : Matrix m n ℚ) (P P' : GL n ℂ) (Q Q' : GL m ℂ) :
    ((Q'⁻¹ * Q).val) * (mapped B P Q * (P⁻¹ * P').val) = mapped B P' Q' := by
  have h := mapped_mul B P (P⁻¹ * P') Q (Q⁻¹ * Q')
  rwa [mul_inv_cancel_left, mul_inv_cancel_left, _root_.mul_inv_rev, inv_inv] at h

theorem mapped_equiv (B : Matrix m n ℚ) (P : GL n ℂ) (Q : GL m ℂ)
    (g : GL n ℂ) (h : GL m ℂ)
    (e : h.val * B.map (algebraMap ℚ ℂ) = B.map (algebraMap ℚ ℂ) * g.val) :
    mapped B (g * P) (h * Q) = mapped B P Q := by
  simp only [mapped, _root_.mul_inv_rev, Units.val_mul]
  rw [← Matrix.mul_assoc (B.map _), ← e]
  simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel_right]

namespace Map

variable (φ : Map X Y)

theorem comm_shift (s t : (turn H i).Mark) (e) :
    (Y.shift' i s t e).val * φ.matrix i =
      φ.matrix i * (X.shift' i s t e).val := by
  have r := (φ.rail' 2 i).ar s t ((turn H i).dock e)
  rw [ArithmeticSystem.tr_dock, ArithmeticSystem.tr_dock] at r
  apply Matrix.map_injective (algebraMap ℚ ℚ_[2]).injective
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul]
  exact r

theorem regular_framed [Tin] (x : X.Valid) (y : Y.Valid) {P Q}
    (h : X.Framed i P) (k : Y.Framed i Q) :
    Visible H i (fun s => mapped (φ.matrix i) (P s) (Q s)) := by
  refine Visible.of_local ?_ (x.local_page.bind ?_)
  · intro s t e
    rw [h.change s t e, k.change s t e, mapped_equiv]
    exact (Matrix.map_mul ..).symm.trans
      ((congrArg (·.map (algebraMap ℚ ℂ)) (φ.comm_shift s t e)).trans (Matrix.map_mul ..))
  · rintro J f ⟨P', hP'⟩
    refine (y.local_chart f).mono ?_
    rintro K g ⟨Q', hQ'⟩
    have a := x.on_course hP' g
    have b := (φ.regular a hQ').visible i
    refine ((k.regular hQ').gl_inv.mul (b.mul (h.regular a))).congr ?_
    intro s
    rw [_root_.mul_inv_rev, inv_inv, mapped_change]

theorem framed_panel [Tin] (x : X.Valid) (y : Y.Valid) {P Q}
    (h : X.Framed i P) (k : Y.Framed i Q) (p : ℕ) [Fact p.Prime] :
    ∃ e : Panel.Map (h.panel p) (k.panel p), e.β = φ.matrix i := by
  obtain ⟨M, hM⟩ := φ.regular_framed x y h k
  refine ⟨⟨φ.rail' p i, M, fun s => ?_⟩, rfl⟩
  change (Q s).val * M.map (see H i s) = _
  rw [hM, mul_mapped]
  rfl

theorem pages_panel {P Q} (h : X.Page f P) (k : Y.Page f Q) (p : ℕ) [Fact p.Prime] (i : Side) :
    ∃ e : Panel.Map (h.panel p i) (k.panel p i), e.β = φ.matrix i := by
  obtain ⟨M, hM⟩ := φ.regular h k
  refine ⟨⟨(φ.pull f).rail' p i, M, fun s => ?_⟩, rfl⟩
  change (Q i s).val * M.map (see J i s) = _
  rw [hM, mul_mapped]
  rfl

variable {φ}

theorem Mono.injective (h : φ.Mono) (i : Side) :
    Function.Injective (φ.matrix i).mulVec := by
  obtain ⟨A, L, hA, hL⟩ := h i
  refine Function.LeftInverse.injective (g := (L.map (algebraMap ℤ ℚ)).mulVec) ?_
  intro v
  rw [mulVec_mulVec, ← hA, ← Matrix.map_mul, hL, Matrix.map_one, one_mulVec] <;> simp

theorem Epi.surjective (h : φ.Epi) (i : Side) :
    Function.Surjective (φ.matrix i).mulVec := by
  obtain ⟨A, L, hA, hL⟩ := h i
  intro v
  refine ⟨(L.map (algebraMap ℤ ℚ)).mulVec v, ?_⟩
  rw [mulVec_mulVec, ← hA, ← Matrix.map_mul, hL, Matrix.map_one, one_mulVec] <;> simp

end Map

end Folio

section

variable {i j : Side} {s : (turn H i).Mark} {t : (turn H j).Mark}

/-- Points conjugate (on the model). -/
def Sees (H : Hall) (σ : ℂ →+* ℂ) (s : (turn H i).Mark) (t : (turn H j).Mark) : Prop :=
  σ.comp (see H i s) = see H j t

namespace Sees

open CategoryTheory

variable {σ : ℂ →+* ℂ} (h : Sees H σ s t)

theorem lift (h : Sees H σ s t) (f : Course H J) :
    Sees J σ (f.lift i s) (f.lift j t) := by
  unfold Sees at *
  rw [see_lift, see_lift, ← RingHom.comp_assoc, h]

include h

-- Following MarkedSystems.Hall.carrier.
def arrow : EtEmbedding (Arch.toGeomPt (speck H s)) (Arch.toGeomPt (speck H t)) where
  hom := σ
  comm := by
    change Sp.map σ ≫ Sp.map (see H i s) = Sp.map (see H j t)
    rw [← Sp.map_comp, h]

def hop : Hop H s t := h.arrow.path

theorem push_hop (f : Course H J) :
    Hop.push f h.hop = (h.lift f).hop :=
  OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath_embedding _ _ _ h.arrow (h.lift f).arrow rfl

end Sees

theorem Hop.nonempty (s : (turn H i).Mark) (t : (turn H j).Mark) :
    Nonempty (Hop H s t) :=
  EtSite.path_nonempty _ _

end

namespace Folio

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : Folio H n} {Y : Folio H m}

/-- Morphisms are determined on one side. -/
theorem Map.eq_of_matrix {φ ψ : Map X Y} {i : Side} (h : φ.matrix i = ψ.matrix i) :
    φ = ψ := by
  apply Map.ext
  funext j
  let s := (turn H i).zero
  let t := (turn H j).zero
  obtain ⟨a⟩ := Hop.nonempty s t
  have e :
      (φ.matrix j).map (algebraMap ℚ ℚ_[2]) * (X.tr 2 s t a).val =
        (ψ.matrix j).map (algebraMap ℚ ℚ_[2]) * (X.tr 2 s t a).val := by
    rw [← φ.ar, ← ψ.ar, h]
  apply Matrix.map_injective (algebraMap ℚ ℚ_[2]).injective
  have h' := congrArg (· * ((X.tr 2 s t a)⁻¹).val) e
  simpa only [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.mul_one] using h'

theorem Map.eq_of_beta {φ ψ : Map X Y} (h : φ.β = ψ.β) : φ = ψ :=
  Map.eq_of_matrix (i := none) h

end Folio

end

end OAI.NumberTheory.Transcendence.GeometricPeriods
