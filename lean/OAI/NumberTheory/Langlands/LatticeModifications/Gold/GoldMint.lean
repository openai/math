module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty.Shuttle.PatrolGlow
public import OAI.NumberTheory.Langlands.LatticeModifications.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.MintMark

/-! # Mint duty geometry -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open MGL FieldSetup Wall Plaque
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}

abbrev Label (S : FieldSetup F) := AutoSpace S.n F

structure Mint (s : Spire l) where
  h : s.Balanced
  c : (s.q.oneShape false h).Center
  t : StringTag p
  scene : Scene (s.q.oneShape false h) l.field
  tags : ∀ j, scene.tag j = t
  splice : (s.q.oneScene false h).Strings → scene.Strings
  cap : ℝ
  close : ∀ ⦃d : ℝ⦄ ⦃x y⦄, d ≤ cap → (s.q.oneScene false h).Near (.const d) x y →
    scene.Near (.const d) (splice x) (splice y)

namespace Mint
variable (m : Mint s)

abbrev str (x : s.q.Pair) : m.scene.Strings := m.splice (fun _ ↦ x.string false)

def root (x : s.q.Pair) := m.c.root m.scene m.t m.tags (m.str x)

def addr (x : s.q.Pair) : Label S :=
  letI := l.action
  MulOpposite.op (m.root x ()) • x.label

def rotate {R} {T : Shape R} {f : FieldOver R.toGround} (C : Scene T f)
    (j : R.JAll) (x : C.Strings) := j • x

lemma rotate_rotate {R} {T : Shape R} {f : FieldOver R.toGround} (C : Scene T f)
    (j k : R.JAll) (x : C.Strings) :
    rotate C j (rotate C k x) = rotate C (j*k) x := (mul_smul j k x).symm

def depth (x : s.q.Pair) : ℝ :=
  m.c.depth m.scene m.t m.tags m.cap (rotate m.scene (m.root x)⁻¹ (m.str x))

/-- The marker fee evaluated at actual poses. -/
def toll (A : Set (Label S)) (x : s.q.Pair) : ℝ :=
  Duty.wall m.depth m.addr A x

end Mint

abbrev box (l : S.Scope p) : Subgroup l.J := J.unit ..

def Solid (l : S.Scope p) (A : Set (Label S)) : Prop :=
  letI := l.action; Duty.mat l.geometry (box l) A

def Clear (l : S.Scope p) (A : Set (Label S)) (Ω : Worth.Mask S) : Prop :=
  letI := l.action; Duty.Sees l.geometry (box l) (closure A) Ω

structure Speed (s : Spire l) (θ : ℝ) : Prop where
  pos : 0 < θ
  le (i) : θ ≤ (s.q.arr false).boxSpeed p s.w i

def fit (s : Spire l) (Ω a : Worth.Mask S) (r : ℝ) : Set s.Pair :=
  { x | r ≤ 0 ∨ ∃ g ∈ (Ω ⊓ a : Worth.Mask S), x.1.Link x.2 s.w r g }

namespace Mint

variable (m : Mint s) {θ : ℝ}

lemma depth_le (x) : m.depth x ≤ m.cap := m.c.depth_le ..

lemma meter (h : 0 ≤ m.cap) : Duty.Meter m.depth := by
  have nn (x) : 0 ≤ m.depth x := m.c.depth_nonneg _ _ _ h
  exact ⟨⟨m.cap, fun x ↦ by rw [abs_of_nonneg (nn x)]; exact m.depth_le _⟩, nn⟩

lemma near {x y : s.q.Pair} (v : Speed s θ) {r : ℝ} (hr : 0 < r)
    (small : θ*r ≤ m.cap)
    (h : s.q.Contact s.w r (x.string false) (y.string false)) :
    m.scene.Near (.const (θ*r)) (m.str x) (m.str y) := by
  apply m.close small
  intro _
  exact Tags.String.Box.mono h (l.field.depth_anti) fun i ↦
    mul_le_mul_of_nonneg_right (v.le i) hr.le

lemma carry {x y : s.q.Pair} (v : Speed s θ) {r : ℝ} (hr : 0 < r)
    (h : s.q.Contact s.w r (x.string false) (y.string false))
    (lt : θ*r < m.depth x) :
    θ*r ≤ m.depth y ∧ (m.root x ())⁻¹ * m.root y () ∈ box l := by
  have pos := mul_pos v.pos hr
  have hy : θ*r ≤ m.c.depth m.scene m.t m.tags m.cap (rotate m.scene (m.root x)⁻¹ (m.str y)) := by
    apply m.c.le_depth _ _ _ (lt.le.trans (m.depth_le x)) (.inr ?_)
    obtain ⟨z,hz,n⟩ := m.c.mem_tube_of_lt_depth m.scene m.t m.tags pos.le lt
    exact ⟨z,hz,((m.near v hr (lt.le.trans (m.depth_le x)) h).symm.smul _).trans n⟩
  have j : (m.root x)⁻¹ * m.root y ∈ (l.roster Unit).JBox :=
    m.c.root_spec m.scene m.t m.tags (pos.trans_le hy)
  refine ⟨?_,(l.roster Unit).mem_JBox.mp j ()⟩
  rw [depth, ← m.c.depth_smul _ _ _ j]
  change θ*r ≤ m.c.depth m.scene m.t m.tags m.cap
    (rotate m.scene ((m.root x)⁻¹ * _) (rotate _ _ _))
  rw [rotate_rotate, mul_assoc, mul_inv_cancel,mul_one]
  exact hy

lemma shuttle {Λ : Type*} {D : Duty s.Pair (Worth.Mask S) Λ} (v : Speed s θ)
    (nn : 0 ≤ m.cap) (ok : letI := l.action; l.geometry.OK) {Ω}
    (h : D.fits = fit s Ω) :
    letI := l.action
    D.Shuttle Prod.fst Prod.snd m.depth m.depth m.addr m.addr θ
      (Duty.reach l.geometry (box l)) := by
  let := l.action
  refine ⟨v.pos, m.meter nn, m.meter nn, fun a r hr ↦ ?_⟩
  rw [h]
  rintro ⟨x,y⟩ (hle|⟨g,hg,link⟩) hx
  · exact (hr.not_ge hle).elim
  obtain ⟨lab,c⟩ := Scope.Quake.Pair.link_iff.mp link
  obtain ⟨hy,j⟩ := m.carry v hr c hx
  refine ⟨hy, ⟨g,_,1⟩, ⟨hg.2,j,trivial⟩, ?_⟩
  change y.label = l.geometry.shift x.label g at lab
  change l.geometry.view (m.addr x) _ = m.addr y
  have : m.addr x = l.geometry.view x.label (1,m.root x (),1) := by
    rw [Geo.view, ok.blur_one, ok.shift_one]
    rfl
  rw [this, ok.act]
  simp [Geo.view, ok.blur_one, ← lab, addr]

end Mint

lemma Speed.of_le {θ} (pos : 0 < θ) (one : θ ≤ 1) (h : ∀ j, θ ≤ s.w j) :
    Speed s θ := by
  refine ⟨pos, ?_⟩
  rintro (v|i)
  · cases v using Fin.cases with
    | zero =>
      unfold Arrangement.boxSpeed
      rcases (s.q.arr false).profile.boxWeight_frame p (s.w ∘ (s.q.arr false).panelEquiv) with
        ⟨_,e⟩ | ⟨i,_,e⟩
      · rwa [e]
      · rw [e]
        nth_rw 1 [← one_mul θ]
        exact mul_le_mul (Nat.one_le_cast.mpr p.2.pos) (h _) pos.le (by positivity)
    | succ i => exact h _
  · exact h _

def unitPlaque (l : S.Scope p) (A : Set (Label S)) : Set (l.setting Unit).D :=
  { x | x () ∈ A }

lemma Mint.toll_eq (m : Mint s) (nn : 0 ≤ m.cap) {A} (h : Solid l A) (x : s.q.Pair) :
    letI := (l.setting Unit).action
    m.c.toll m.scene m.t m.tags (unitPlaque l A) m.cap (m.str x) (fun _ ↦ x.label)
      = m.toll A x := by
  let := (l.setting Unit).action
  rw [m.c.toll_root _ _ _ _ _ nn]
  · rfl
  · let := l.action
    intro y hy j hj
    change y () ∈ (MulOpposite.op (j ()) • ·) ⁻¹' A
    rwa [h.2 _ ((l.roster Unit).mem_JBox.mp hj ())]

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
