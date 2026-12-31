module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.DeckMark
public import OAI.NumberTheory.Langlands.Hyper.Stable
import OAI.NumberTheory.Langlands.Harmonic.StableRing

/-!
# Cutoff transitions on deck coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album


open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}

open Harmonic PTensor CompactlySupported

variable [G.DivPull] [HaveOmega k] {M N : Cutoff}

def cutBand (A : Album k G H) (h : M ≤ N) : (A.band N).Hom (A.band M) where
  app P := H.dropMap (A.trial P) h
  pres P X := (H.dropBridge (A.trial P) h X).internal.degree
  natural := act_drop N h

namespace Dance

variable {Γ : Type} [Group Γ] (r : A.Dance P Γ) (E : Twist Γ) (h : M ≤ N)

private lemma stable
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {a : Grade ℂ V} {b : Grade ℂ W} {i f} (t : a.Through b i f) :
    (TwistBy.gr E a).Through (TwistBy.gr E b) i (TwistBy.post f) where
  degree := TwistBy.degree _ t.degree _
  mono hi hx e := LinearMap.ext fun l =>
    t.mono hi ((TwistBy.homog ..).mp hx l) (DFunLike.congr_fun e l)
  epi {_ x} hi hx :=
    let g := (TwistBy.homog ..).mp hx
    ⟨t.back.comp x, (TwistBy.homog ..).mpr (fun l => t.back_pres (g l)),
     LinearMap.ext fun l => t.back_right hi (g l)⟩

def cut : Cycle (r.W N E) (r.W M E) 0 := (A.cutBand h).cycle r E

lemma cut_id (N) (X) (x : (r.W N E).obj X) :
    (r.cut E le_rfl).app X x = x :=
  LinearMap.ext fun l =>
    ((H.dropBridge _ le_rfl _).congr .id (DFunLike.congr_fun (H.pullB_id ..))
      (fun _ => rfl) (x l)).trans (Palette.Bridge.id_map _)

lemma cut_comp {L} (g : L ≤ M) (X x) :
    (r.cut E g).app X ((r.cut E h).app X x) = (r.cut E (g.trans h)).app X x :=
  let a := H.dropBridge (A.trial P) h (r.up X)
  let b := H.dropBridge (A.trial P) g (r.up X)
  let c := H.dropBridge (A.trial P) (g.trans h) (r.up X)
  LinearMap.ext fun l =>
    (a.map_map b (x l)).trans ((b.comp a).congr c
      (H.shrink_comp h g P.n) (fun _ => rfl) _)

lemma through :
    ((A.band N).internal r E).Through ((A.band M).internal r E)
      M.val (r.cut E h) :=
  fun X => stable E (H.through (A.trial P) h (r.up X))

def lower : r.Total N E →ₗ[ℂ] r.Total M E := Hyper.H.post (r.cut E h)

lemma hear_lower (l x) :
    r.hear M E l (r.lower E h x) = H.dropH _ h (r.hear N E l x) :=
  congrArg RingH.ofH ((A.cutBand h).slice_post r E l x)

variable {d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ} {d : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ}

lemma lower_c₁ (p : A.Powers d₀) (v) :
    r.lower E h (r.c₁ N E p v) = r.c₁ M E p v := by
  let x := ((p.trio.downE r E).boundary (r.send E (r.ch E v))).val
  change Hyper.H.post _ (Hyper.H.post ((p.gradeTwo N).entryE r E) x) =
    Hyper.H.post ((p.gradeTwo M).entryE r E) x
  rw [Hyper.H.post_post]
  refine DFunLike.congr_fun (Hyper.H.post_congr rfl ?_) _
  exact fun X y => LinearMap.ext fun l =>
    (H.dropBridge (A.trial P) h (r.up X)).entry (x := y l) rfl

variable [SplitResult] (p : A.Plays d₀ d)

include p in
lemma top_ext {i x y} (hx : x ∈ r.top N E i) (hy : y ∈ r.top N E i)
    (he : ∀ l, r.hear N E l x = r.hear N E l y) : x = y := by
  obtain ⟨x,rfl⟩ := (r.top_iff N E p i _).mp hx
  obtain ⟨y,rfl⟩ := (r.top_iff N E p i _).mp hy
  simp_rw [hear_swing] at he
  exact congrArg _ (Subtype.ext (leftSlice_ext fun l =>
    ((p.recital P).realizes N).injective (he l)))

lemma lower_swing (i x) : r.lower E h (r.swing N E p i x) = r.swing M E p i x := by
  refine r.top_ext E p (Internal.Upper.post_top _ _ (r.through E h).pres
    (r.swing_top N E p i x)) (r.swing_top M E p i x) (fun l => ?_)
  rw [hear_lower,hear_swing,hear_swing]
  exact (p.prepared P).drop_play h _

end Dance
end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
