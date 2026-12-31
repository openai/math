module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Catenation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Orders
public import OAI.NumberTheory.Langlands.FundamentalCurve.Matched

@[expose] public section
noncomputable section

/-!
# Signed orders and modules in comparisons

Given a comparison of ordinary orders over a common presentation site,
we also have comparisons of signed orders, and of module presentations.
For the latter we give base change along every arrow linking tests on
the two sites. As always in Soft comparisons, this is a particularly
strict compatibility statement (extension on strands).
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Display TopologicalSpace
open scoped CompactlySupported

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {k l m : Type} [CommRing k] [CommRing l] [CommRing m]
  {C : Display m} {D : Display k} {E : Display l}
  {e : Retag k m} {d : Retag l m}

namespace Marks

def view (F : View e D C) (L : Marks X C) : Marks X D :=
  ⟨fun a => (L.ord a).view F⟩

/-- Comparison of ordinary orders over a common site. -/
structure Binding (F : View e D C) (G : View d E C) (M : Marks X D) (N : Marks Y E)
    (t : Pattern.Twist Y X) where
  L : Marks X C
  left (a) : (L.ord a).view F = M.ord a
  right (a) : (L.ord a).view G = N.ord (a.twist t)

variable {F : View e D C} {G : View d E C}
  {M : Marks X D} {N : Marks Y E} {t : Pattern.Twist Y X} (b : Binding F G M N t)

section
variable [IsSite C] [IsSite D] [IsDenseView F]

/-- Signed order criterion pulls and reflects. -/
theorem signed_view_iff {L : Marks X C} (s f) (I : Frac (L.patch s)) :
    (L.view F).Signed s f (I.view F) ↔ L.Signed s f I := by
  constructor
  · intro p
    obtain ⟨a,b,u,v,w,q⟩ := p.diff
    refine ⟨?_,a,b,u,v,w,?_⟩
    · refine (Frac.viewIso F).injective ?_
      change Frac.view F _ = Frac.view F _
      rw [Frac.view_mul,Frac.view_frac]; exact p.clip
    · refine (Frac.viewIso F).injective ?_
      change Frac.view F _ = Frac.view F _
      rw [Frac.view_mul,Frac.view_frac,Frac.view_frac]; exact q
  · intro p
    obtain ⟨a,b,u,v,w,q⟩ := p.diff
    refine ⟨?_,a,b,u,v,w,?_⟩
    · have l := congrArg (Frac.view F) p.clip
      rw [Frac.view_mul,Frac.view_frac] at l
      exact l
    · have l := congrArg (Frac.view F) q
      rw [Frac.view_mul,Frac.view_frac,Frac.view_frac] at l
      exact l

theorem signed_joint {L : Marks X C} (h : (L.view F).Fracs)
    {s : Compacts X} {f : C_c(X,ℝ)} (hf : tsupport f ⊆ (s : Set X)) :
    L.Signed s f (L.frac s f) ∧ (L.frac s f).view F = (L.view F).frac s f := by
  have ne : ∃ I, L.Signed s f I := by
    refine ⟨((L.view F).frac s f).unview F, (signed_view_iff (F := F) _ _ _).mp ?_⟩
    erw [Frac.view_unview]; exact h.signed hf
  have p : L.Signed s f (L.frac s f) := by unfold frac; rw [dite_eq_left ne]; exact ne.choose_spec
  exact ⟨p,(h.frac_unique ((signed_view_iff (F := F) _ _ _).mpr p)).symm⟩

end

namespace Binding

theorem left_patch (s) : (b.L.patch s).view F = M.patch s :=
  congrArg Eqn.patch (b.left _)

theorem right_m (s) : (b.L.m s).view G = N.m (t.regionOf s) := by
  unfold Marks.m
  rw [b.right,t.twist_regionOf]

theorem right_patch (s) : (b.L.patch s).view G = N.patch (t.regionOf s) :=
  congrArg Eqn.patch (b.right_m s)

section
variable [IsSite C] [IsSite D] [IsSite E] [IsDenseView F] [IsDenseView G]

theorem both_frac (p : M.Fracs) (q : N.Fracs)
    (s : Compacts X) (f : C_c(X,ℝ)) (hf : tsupport f ⊆ (s : Set X)) :
    (b.L.frac s f).view F ≍ M.frac s f ∧
    (b.L.frac s f).view G ≍ N.frac (t.regionOf s) (t.signedProfiles f) := by
  have l : b.L.view F = M := Marks.ext b.left
  obtain ⟨j,left⟩ := signed_joint (show (b.L.view F).Fracs by rwa [l]) hf
  refine ⟨(heq_of_eq left).trans (show (b.L.view F).frac s f ≍ _ by rw [l]), ?_⟩
  have cast {U V : E.Patch} (e : U = V) {I : Frac U} {J : Frac V} :
      I.image e.ge = J → I ≍ J := by subst e; simp
  apply cast (b.right_patch s)
  symm
  apply q.frac_unique
  obtain ⟨a,c,u,v,w,p'⟩ := j.diff
  refine ⟨?_,_,_,t.twist_profile u,t.twist_profile v,fun y => ?_,?_⟩
  · have z := congrArg (fun I => (I.view G).image (b.right_patch s).ge) j.clip
    rw [Frac.view_mul,m0_eq,Frac.view_frac,b.right_m,Frac.image_mul,Frac.image_frac] at z
    exact z
  · rw [t.signedProfiles_apply,w,mul_sub]; rfl
  · have z := congrArg (fun I => (I.view G).image (b.right_patch s).ge) p'
    rw [Frac.view_mul,Frac.view_frac,Frac.view_frac,b.right,b.right,Frac.image_mul,Frac.image_frac,
      Frac.image_frac] at z
    exact z

theorem of_across
    (h : ∀ a, (Ambient.across F G).eqn (M.ord a) = N.ord (a.twist t)) :
    Nonempty (Binding F G M N t) :=
  ⟨⟨⟨fun a => (Eqn.viewIso F).symm (M.ord a)⟩, fun _ => (Eqn.viewIso F).apply_symm_apply _, h⟩⟩

end

theorem left_string (a n) :
    (b.L.string a n).view F = M.string a n := b.left _

theorem right_string (a n) :
    (b.L.string a n).view G = N.string (a.twist t) n := by
  unfold Marks.string
  rw [b.right,Pattern.twist_smul]

end Binding

open CategoryTheory Soft

variable [LocallyCompactSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y]

/-- Therefore, base change along any cross arrow.
Use with any combination of left/right strings. -/
theorem extension_of_views (p : M.Law) (q : N.Law) (a c)
    (s : ℕ → C.Eqn) (left : ∀ n, (s n).view F = M.string a n)
    (right : ∀ n, (s n).view G = N.string c n)
    {U V} (f : G.obj V ⟶ F.obj U) :
    Strand.Extension (p.strand U a) (q.strand V c) (coeff (baseMap f)) := by
  constructor
  intro n
  change Ideal.map _ ((M.string a n).on U) = (N.string c n).on V
  rw [← left,← right]
  exact (s n).map f

end Marks

variable [IsSite C]

variable {G H : Ground} [G.Places] [H.Places]

namespace Readback

variable [G.OrbitRules]
variable {T : G.Z → DisplayMap D D} {S : H.Z → DisplayMap E E} {w : UnaryWitness T S}
variable {M : Marks G.Pt D} {N : Marks H.Pt E} (r : Readback w M N)

abbrev unaryTwist := Ground.ptPush r.pt r.factor r.pos

theorem binding [IsSite D] [IsSite E] (i : View e D C) (j : View d E C)
    [IsDenseView i] [IsDenseView j]
    (h : ∀ I, (Ambient.across i j).eqn I = w.eqn I) :
    Nonempty (Marks.Binding i j M N r.unaryTwist) := by
  refine Marks.Binding.of_across fun a => ?_
  rw [h]
  exact r.ord (Ground.ptPush_match ..)

end Readback

namespace Calibrated
variable {F : Frame k G.Z} {F' : Frame l H.Z} {sep sep'}
variable {w : CalibrationWitness F F' sep sep'}
  {M : Marks G.Pt (F.oneStage sep)} {M' : Marks H.Pt (F'.oneStage sep')}
  {N : Marks G.Z (F.twoStage sep)} {N' : Marks H.Z (F'.twoStage sep')}
  (r : Calibrated w M M' N N')

def binaryTwist : Pattern.Twist H.Z G.Z where
  base := ⟨w.motion.symm.toEquiv,r.continuous_symm,r.continuous⟩
  factor := fun _ => r.common
  continuous := continuous_const
  pos _ := r.common_pos

theorem match_twist (a) :
    MatchOrder w.motion (fun _ => r.common) a (a.twist r.binaryTwist) where
  carrier x := by
    change w.motion.symm (w.motion x) ∈ a.carrier ↔ _
    rw [w.motion.symm_apply_apply]
  height x := by
    change r.common * a (w.motion.symm (w.motion x)) = _
    rw [w.motion.symm_apply_apply]


theorem binding₂ [IsSite (F.twoStage sep)] [IsSite (F'.twoStage sep')]
    (i : View e (F.twoStage sep) C) (j : View d (F'.twoStage sep') C)
    [IsDenseView i] [IsDenseView j]
    (h : ∀ I, (Ambient.across i j).eqn I = w.eqn₂ I) :
    Nonempty (Marks.Binding i j N N' r.binaryTwist) := by
  refine Marks.Binding.of_across fun a => ?_
  rw [h]
  exact r.ord₂ (r.match_twist a)

end OAI.NumberTheory.Langlands.FundamentalCurve.Calibrated
