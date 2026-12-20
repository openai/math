module

public import OAI.NumberTheory.RankCircuits.Freeze.Geode
public import OAI.NumberTheory.RankCircuits.Flags.Drop

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth
open Arena St


variable {g h : Scale} {A : Arena h} {B : Arena g} {V : A.Obj} {W : B.Obj}

namespace Mine

private theorem clip_error {a b : h.R} {X : V.Pt} (hx : X.box a) (F : V.Pt) :
    |(X.d F ^ 2 - X.d (F.clip b) ^ 2) - (F.norm ^ 2 - (F.clip b).norm ^ 2)| ≤
      2*a*F.d₁ (F.clip b) := by
  rw [abs_le]
  constructor <;> flat X F using hx <;> cash

private theorem tail_d₁ {a b : h.R} {X : V.Pt} (hx : X.box a)
    (hab : a ≤ b) (F : V.Pt) :
    (b-a)*F.d₁ (F.clip b) ≤ X.d F ^ 2 := by
  flat X F using hx
  cash

theorem replacement {X Z : V.Pt} (hx : X.Fits g) (hz : Z.Fits g) (lo : ⊥ < g)
    (hi : g ≤ h) (J : Loss V) (F : V.Pt) (k : X.d F ≼ 1) :
    ∃ F' : V.Pt, F'.Fits g ∧ X.d F' ≼ 1 ∧
      X.d F ^ 2 - Z.d F ^ 2 =ₐ[2] X.d F' ^ 2 - Z.d F' ^ 2 ∧ J F' ≤ J F := by
  obtain ⟨a,ha,ma,x,z⟩ := hx.both hz
  let c := h.res g.v
  let b := a + (1+a)*c
  have mc : g.Mod c.val := by unfold c; rtrop
  have p : 0 < c := by unfold c; rtrop
  have cp : 1 ≺ c := by unfold c; rtrop
  have mb : g.Mod b.val := by unfold b; rtrop
  have ab : a ≤ b := by unfold b; cash
  refine ⟨F.clip b, F.fits_clip mb, ?_, ?_, J.clip ..⟩
  · have r := X.d_clip F b
    rw [(x.mono ab).clip] at r
    trop
  · have t := tail_d₁ x ab F
    rw [show b-a = (1+a)*c by unfold b; ring] at t
    trop [clip_error (b := b) x F, clip_error (b := b) z F]

variable {X Z : V.Pt} {J : Loss V} {P t : ℝ}

private theorem support (hx : X.Fits g) (hz : Z.Fits g) (lo : ⊥ < g)
    (hi : g ≤ h)
    (a : ∀ F : V.Pt, F.Fits g → X.d F ≼ 1 →
      h.ofReal P * (1 + (X.d F ^ 2 + 3*h.ofReal t^2 - Z.d F ^ 2)/(2*h.ofReal t)) ≤ₐ[2] J F) :
    SupportLine X Z (h.ofReal P) (h.ofReal t) J := by
  intro F k
  obtain ⟨F',f,j,e,v⟩ := replacement hx hz lo hi J F k
  refine AlmostLE.trans ?_ ((a F' f j).trans (.of_le v))
  apply AlmostEq.le
  apply AlmostEq.mul_left _ (by trop)
  apply AlmostEq.add (.refl _)
  rw [div_eq_mul_inv,div_eq_mul_inv]
  apply AlmostEq.mul_right _ (by trop)
  trop

section

variable {a b : h.R} {c d : g.R}

theorem tracks_add (x : Tracks a c) (y : Tracks b d) : Tracks (a+b) (c+d) := by rtrop
theorem tracks_sub (x : Tracks a c) (y : Tracks b d) : Tracks (a-b) (c-d) := by rtrop
theorem tracks_mul (x : Tracks a c) (y : Tracks b d) : Tracks (a*b) (c*d) := by
  rtrop +ring [(a.val-c.val)*b.val, c.val*(b.val-d.val)]
theorem tracks_sq (x : Tracks a c) : Tracks (a^2) (c^2) := by simpa [sq] using tracks_mul x x

private theorem tracks_back (x : Tracks a c) (y : Tracks b d)
    (k : c ≤ₐ[2] d) : a ≤ₐ[2] b := by rtrop

end

variable {n : Type} [Fintype n]

theorem calibrated_pull {Y : Panel n → V.Pt} {x} {K : Loss W}
    (D : V.Drop W) (lo : ⊥ < g) (hi : g ≤ h)
    (fits : ∀ p, (Y p).Fits g)
    (tracks : ∀ F : V.Pt, F.Fits g → Tracks (J F) (K (D F)))
    (c : Calibrated (fun p => D (Y p)) x K) :
    Calibrated Y x J where
  matches_price p := by rtrop [tracks _ (fits p), c.matches_price p]
  supports p t ht := by
    apply support (fits p) (fits _) lo hi
    intro F f k
    have u := D.d (fits p) f
    have v := D.d (fits (p.flow x t)) f
    refine tracks_back ?_ (tracks F f) (c.supports p ht (D F) (by rtrop))
    rw [div_eq_mul_inv,div_eq_mul_inv]
    refine tracks_mul (by rtrop) (tracks_add (by rtrop) (tracks_mul ?_ (by rtrop)))
    exact tracks_sub (tracks_add (tracks_sq u) (by rtrop)) (tracks_sq v)

end Mine
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
