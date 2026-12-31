module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil.Band.AnvilBand

/-!
# Painted samples as roots of the windows

On the low-depth base we can choose a painting: at each panel,
pivot and exact shear, sustaining agreement with the loupe pivot
through each high depth there; Witt values for the digits, realizing
the shear coordinates after scaling by the low-depth unit of length,
modulo the tag and high depth.

Paintings allow re-centering as far as high depth, with norm tests
on differences of the digits (constant coefficients).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {r : S.Reading}


open _root_.WittVector

def Band.scale (B : Band q r) (i) := teichmuller p (B.b i)

lemma Band.scales (B : Band q r) (i) :
    B.scale i ∈ Tags.integralDepth p (Grain p) (B.lo i) :=
  Tags.teich_integralDepth.mpr (B.norm i).le

lemma Band.le (B : Band q r) (i) : B.lo i ≤ B.hi i := le_add_of_nonneg_right B.pos.le

abbrev Coord (q : l.Quake) (r : S.Reading) (i : S.clock.Osc) := q.shape.markCoord r i.1 i.2

/-- Painting at a sample. -/
structure Paint (B : Band q r) (X : q.Loupe r) (y : q.Pair) where
  stable : Static X.center y
  a (j : S.clock.Panel) : (q.shape.mark r j).UpperIdx → Ainf p
  f (j) : q.shape.InkFrame r j (FrameRing p)
  prev (j) : Coset.mk (Ainf p) (f j) = y.prev r j
  post (j) : Coset.mk (Ainf p) ((q.shape.mark r j).ink (f j) (a j) *
    (q.shape.mark r j).diag (q.readTag r j)) = y.post r j
  agree (i) : Gauge.Congr (D p (B.hi i)) (X.frame i.1) (f i.1)

  w : S.clock.Osc → Ainf p
  spec (i : S.clock.Osc) : a i.1 (Coord q r i) - B.scale i * w i ∈ I q i.1 (B.hi i)

namespace Paint

variable {B : Band q r} {X : q.Loupe r} {x y : q.Pair} (M : Paint B X x) (N : Paint B X y)
variable (i : S.clock.Osc) {t : ℝ}

def digit (M : Paint B X x) (i : S.clock.Osc) : Grain p := (constantCoeff (M.w i)).val

def blank (B : Band q r) (X : q.Loupe r) : Paint B X X.center where
  stable := fun _ _ => rfl
  a _ := 0
  f := X.frame
  prev := X.pre
  post j := by simpa using X.post j
  agree _ := .refl ..
  w := 0
  spec _ := by simp

@[simp] lemma blank_digit : (blank B X).digit i = 0 := by simp [digit, blank]

def root (M : Paint B X x) : q.Loupe r where
  center := x
  frame j := (q.shape.mark r j).ink (M.f j) (M.a j)
  pre j := Step.mk_ink.trans (M.prev j)
  post := M.post

@[simp] lemma blank_root : (blank B X).root = X := by simp [root,blank]

lemma plate (h : t ≤ B.hi i) : Plate X x i.1 t (M.a i.1) :=
  Scribe.plate ⟨(M.agree i).mono (Danti h), M.prev _, M.post _⟩

lemma invisible : M.a i.1 (Coord q r i) ∈ I q i.1 (B.lo i) := by
  have sc : B.scale i * M.w i ∈ I q i.1 (B.lo i) :=
    Ideal.mul_mem_right _ _ (Submodule.mem_sup_left (B.scales i))
  simpa using add_mem (Ianti (B.le i) (M.spec i)) sc


include M in
lemma mem : x ∈ X.shell B.lo :=
  ⟨M.stable, fun i => (plate_hits (M.plate i (B.le i)) i.2).mpr (M.invisible i)⟩

lemma within : M.root.shell B.lo ⊆ X.shell B.lo := by
  intro y hy
  refine ⟨fun h s => (M.stable h s).trans (hy.1 h s), fun i => ?_⟩
  obtain ⟨a,e,pl⟩ := Step.raster_ink.mp (hy.2 i)
  apply (plate_hits (pl.congr ((M.agree i).symm.mono (Danti (B.le i)))) i.2).mpr
  rw [e]
  exact M.invisible i

lemma hits (lo : B.lo i ≤ t) (hi : t ≤ B.hi i) :
    M.root.Hits y i t ↔ ‖N.digit i - M.digit i‖ ≤ Real.exp (B.lo i - t) := by
  have pl : Plate M.root y i.1 t (N.a i.1 - M.a i.1) :=
    ((N.plate i hi).congr ((M.agree i).mono (Danti hi))).sub _
  rw [plate_hits pl i.2, Pi.sub_apply]
  have he : N.a i.1 (Coord q r i) - M.a i.1 (Coord q r i)
      - B.scale i * (N.w i - M.w i) ∈ I q i.1 t := by
    rw [mul_sub, sub_sub_sub_comm]
    exact Ianti hi (sub_mem (N.spec i) (M.spec i))
  have iff : N.a i.1 (Coord q r i) - M.a i.1 (Coord q r i) ∈ I q i.1 t ↔
      B.scale i * (N.w i - M.w i) ∈ I q i.1 t :=
    ⟨fun h => by simpa using sub_mem h he, fun h => by simpa using add_mem he h⟩

  have hle : t - B.lo i ≤ B.h := sub_le_iff_le_add'.mpr hi
  apply iff.trans
  have := (q.tag i.1).radius_mul (sub_nonneg.mpr lo)
    (Tags.intDepth_anti hle (B.tag _)) (B.scales i)
    (by simpa [Band.scale] using B.norm i) (N.w i - M.w i)
  simpa only [add_sub_cancel, map_sub, neg_sub] using! this

lemma exists_paint (hy : y ∈ X.shell B.lo) : Nonempty (Paint B X y) := by
  choose d a f s hd using B.pivot hy
  have prep (i : S.clock.Osc) :
      ∃ w, a i.1 (Coord q r i) - B.scale i * w ∈ I q i.1 (B.hi i) := by
    have pl := (s i.1).plate.mono (Danti ((B.le i).trans (hd _ i.2)))
    obtain ⟨c,hc⟩ := (q.tag i.1).exists_radius B.pos.le (B.tag _) (B.scales i)
      (by simpa [Band.scale] using B.norm i)
      ((plate_hits pl i.2).mp (hy.2 i))
    exact ⟨_,hc⟩
  choose w hw using prep
  exact ⟨hy.1,a,f,fun j => (s j).prev, fun j => (s j).post,
    fun i => (s i.1).agree.mono (Danti (hd _ i.2)),w,hw⟩

end Paint

/-- Realize arbitrary digit motions with painted paths. -/
def Swing (B : Band q r) (X : q.Loupe r) (u : ℝ) : Prop :=
  ∀ (y) (M : Paint B X y) (A : Arena p) (δ : S.clock.Osc → unitBall A.B),
    ∃ path : A.Point → q.Pair, q.Varies path y u ∧
      (∀ x, ∃ N : Paint B X (path x), ∀ i, N.digit i = M.digit i + (x.eval (δ i)).val) ∧
      (∀ x, (∀ i, x.eval (δ i) = 0) → path x = y)

theorem window {B : Band q r} {X : q.Loupe r} {u m : ℝ}
    (hs : Swing B X u) (hv : B.Valid m) :
    ∃ W : q.Cell r m, W.x = X ∧ W.lo = B.lo ∧ W.hi = B.hi ∧ Chart W u := by
  classical
  let d (y : q.Pair) : S.clock.Osc → Grain p :=
    if y = X.center then 0 else if hy : y ∈ X.shell B.lo then
      (Paint.exists_paint hy).some.digit else 0
  have hd (y) (hy : y ∈ X.shell B.lo) : ∃ N : Paint B X y, d y = N.digit := by
    by_cases he : y = X.center
    · subst y; exact ⟨Paint.blank B X,by ext i; simp [d]⟩
    · exact ⟨(Paint.exists_paint hy).some,by simp only [d,he,hy,ite_false,dite_eq_left]⟩
  have test {x} (M : Paint B X x) {y} (hy : y ∈ X.shell B.lo) (i) {t} (lo : B.lo i ≤ t)
      (hi : t ≤ B.hi i) :
      M.root.Hits y i t ↔ ‖d y i - M.digit i‖ ≤ Real.exp (B.lo i - t) := by

    obtain ⟨N,e⟩ := hd y hy
    rw [e]; exact M.hits N i lo hi
  have box {x} (M : Paint B X x) (z) (hz : z ∈ Set.Icc B.lo B.hi) :
      M.root.shell z =
        {y ∈ X.shell B.lo | ∀ i, ‖d y i - M.digit i‖ ≤ Real.exp (B.lo i - z i)} := by
    ext y; constructor
    · intro h
      have hy := M.within (M.root.antitone_shell hz.1 h)
      exact ⟨hy, fun i => (test M hy i (hz.1 i) (hz.2 i)).mp (h.2 i)⟩
    · rintro ⟨hy,h⟩
      exact ⟨fun e s => (M.stable e s).symm.trans (hy.1 e s),
        fun i => (test M hy i (hz.1 i) (hz.2 i)).mpr (h i)⟩

  let W : q.Cell r m :=
    ⟨X,B.lo,B.hi,hv,d,fun {z} hz => by simpa using! box (Paint.blank B X) z hz⟩
  refine ⟨W,rfl,rfl,rfl,
    { strict := fun i => ⟨(B.b i).val,B.norm i⟩
      zero := show d X.center = 0 from ite_eq_left rfl
      hits := fun hy i _ lo hi => by simpa using! test (Paint.blank B X) hy i lo hi
      full := ?_
      lift := ?_ }⟩
  · intro a ha
    let A : Arena p := { B := Grain p, incl := RingHom.id _, bound := Witt.DepthBound.id }
    let x : A.Point := ⟨RingHom.id (unitBall (Grain p)),Witt.DepthBound.id,rfl⟩
    obtain ⟨path,-,hp,-⟩ := hs _ (Paint.blank B X) A (fun i => ⟨a i,ha i⟩)

    obtain ⟨N,e⟩ := hp x
    have eq : N.digit = a := by ext i; rw [e, Paint.blank_digit, zero_add]; rfl
    rw [← eq]
    exact ⟨N.root,fun _ hz => box N _ hz⟩
  · intro y hy A δ
    obtain ⟨M,he⟩ := hd y hy
    obtain ⟨path,hv,hp,h0⟩ := hs y M A δ
    refine ⟨path,hv,fun x => ?_,h0⟩
    obtain ⟨N,e⟩ := hp x
    refine ⟨N.mem,fun i => ?_⟩
    have := (test N N.mem i (B.le i) le_rfl).mp (N.root.hits_center ..)
    rw [e, ← he] at this
    exact this

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil
