module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PatternLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FracRestrict

@[expose] public section
noncomputable section

/-!
# Transport of signed orders
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open Sites TopologicalSpace
open scoped CompactlySupported

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {k : Type} [CommRing k] {D E : Display k}

/-- Transport of a signed order under pullback, including designation.
We state this for arbitrary display maps; hence applies also to pullbacks
of the *type* of comparison (e.g. restriction to a smaller site). -/
def Follows (M : Marks X D) (N : Marks Y E)
    (F : DisplayMap E D) (s : Compacts X) (t : Compacts Y)
    (f : C_c(X, ℝ)) (g : C_c(Y, ℝ)) : Prop :=
  ∃ e : N.patch t = (M.patch s).restrict F,
    ((M.frac s f).restrict F).image e.le = N.frac t g

variable [IsSite D] [IsSite E]
variable {M : Marks X D} {N : Marks Y E}
variable {F : DisplayMap E D} {s : Compacts X} {t : Compacts Y}
variable {f : C_c(X, ℝ)} {g : C_c(Y, ℝ)}

theorem Fracs.follows_of_diff (m : M.Fracs) (n : N.Fracs)
    (zero : (M.m s).restrict F = N.m t)
    {a b : Pattern X} {c d : Pattern Y}
    (pa : a.Profile s) (pb : b.Profile s) (pc : c.Profile t) (pd : d.Profile t)
    (ef : ∀ x, f x = a x - b x) (eg : ∀ y, g y = c y - d y)
    (top : (M.ord a).restrict F = N.ord c)
    (bot : (M.ord b).restrict F = N.ord d) :
    M.Follows N F s t f g := by
  obtain ⟨i,p⟩ := m.signed_of_diff pa pb ef
  have e : N.patch t = (M.patch s).restrict F :=
    congrArg Display.Eqn.patch zero.symm
  refine ⟨e, (n.frac_unique ⟨?_, c, d, pc, pd, eg, ?_⟩).symm⟩
  · have h := congrArg (fun I => (I.restrict F).image e.le) i.clip
    unfold Marks.m at zero
    rw [Frac.restrict_mul, Frac.restrict_frac, zero, Frac.image_mul, Frac.image_frac] at h
    exact h
  · have h := congrArg (fun I => (I.restrict F).image e.le) p
    rw [Frac.restrict_mul, Frac.restrict_frac, Frac.restrict_frac,
      top, bot, Frac.image_mul, Frac.image_frac, Frac.image_frac] at h
    exact h

theorem Fracs.follows_same {N' : Marks X E} (m : M.Fracs) (n : N'.Fracs)
    (hf : tsupport f ⊆ (s : Set X))
    (r : ∀ a, (M.ord a).restrict F = N'.ord a) :
    M.Follows N' F s s f f := by
  obtain ⟨_,_,pa,pb,ef⟩ := Pattern.exists_diff hf
  exact m.follows_of_diff n (r _) pa pb pa pb ef ef (r _) (r _)

theorem realize_diff [T2Space Y] {a b : Pattern Y} (pa : a.Profile t) (pb : b.Profile t) :
    ∃ g : C_c(Y, ℝ), tsupport g ⊆ (t : Set Y) ∧ ∀ y, g y = a y - b y := by
  have h : tsupport (a.height - b.height) ⊆ (t : Set Y) := by
    apply closure_minimal _ t.isCompact.isClosed
    intro x hx
    by_contra n
    apply hx
    rw [Pi.sub_apply,Pattern.of_notMem (by rwa [pa.carrier]),
      Pattern.of_notMem (by rwa [pb.carrier]),sub_self]
  exact ⟨⟨⟨_,pa.continuous.sub pb.continuous⟩,
    t.isCompact.of_isClosed_subset (isClosed_tsupport _) h⟩, h, fun _ => rfl⟩

/-- Applies to binary translations and interchange, and unary turns. -/
theorem Fracs.follows_twist [T2Space Y] (m : M.Fracs) (n : N.Fracs)
    (hf : tsupport f ⊆ (s : Set X))
    (w : Pattern.Twist Y X)
    (r : ∀ a, (M.ord a).restrict F = N.ord (a.twist w)) :
    ∃ t g, M.Follows N F s t f g ∧
      (t : Set Y) = w.base ⁻¹' (s : Set X) ∧ tsupport g ⊆ (t : Set Y) ∧
      ∀ y, g y = w.factor y * f (w.base y) := by
  let t := ((Pattern.baseOn s).twist w).foot
  have prof {a : Pattern X} (p : a.Profile s) : (a.twist w).Profile t := by
    refine ⟨SetLike.coe_injective ?_, w.continuous.mul (p.continuous.comp w.base.continuous)⟩
    rw [Pattern.coe_foot, Pattern.carrier_twist,p.carrier]
    rfl
  obtain ⟨a,b,pa,pb,e⟩ := Pattern.exists_diff hf
  obtain ⟨g,hg,eg⟩ := realize_diff (prof pa) (prof pb)
  refine ⟨t,g,m.follows_of_diff n ?_ pa pb (prof pa) (prof pb) e eg (r _) (r _),
    rfl,hg,fun y => ?_⟩
  · rw [Marks.m, r]
    exact congrArg N.ord (Pattern.ext' rfl fun _ => mul_zero _)
  · rw [eg,Pattern.twist_apply,Pattern.twist_apply,e,mul_sub]

open Ground

variable {G : Ground} [G.Places] [G.IntersectionRules]

/-- Signed transverse restriction. The last line is the scaled signed contact integral,
written as positive-part minus negative-part (both integrals scaled; both finite). -/
theorem Fracs.follows_transverse [T2Space G.Pt]
    {M : Marks G.Z D} {N : Marks G.Pt E} (m : M.Fracs) (n : N.Fracs)
    {s : Compacts G.Z} {f : C_c(G.Z, ℝ)} (hf : tsupport f ⊆ (s : Set G.Z))
    {x y : G.Z} (off : x / y ∉ s)
    (r : ∀ (a : Pattern G.Z) b, x / y ∉ a.carrier → G.Restriction x y a b →
      (M.ord a).restrict F = N.ord b) :
    ∃ t g, M.Follows N F s t f g ∧
      (t : Set G.Pt) = G.incidence x y s ∧ tsupport g ⊆ (t : Set G.Pt) ∧
      ∀ q, g q = (G.D (.bulge s f) x y q).toReal - (G.D (.bulge s (-f)) x y q).toReal := by
  have h : tsupport ⇑(-f) ⊆ (s : Set G.Z) := by
    change tsupport (-⇑f) ⊆ _
    simpa using hf
  have z : x / y ∉ (Pattern.baseOn s).carrier := off
  obtain ⟨p,k⟩ := IntersectionRules.restrict z
  let t := p.foot
  have ht : (t : Set G.Pt) = G.incidence x y s := k.carrier
  have m0 : (M.m s).restrict F = N.m t := by
    apply r _ _ z
    refine ⟨ht, fun q => ?_⟩
    change ENNReal.ofReal 0 = G.D 0 x y q
    simp
  have step {a : Pattern G.Z} (pa : a.Profile s) :
      ∃ c : Pattern G.Pt, c.Profile t ∧ (M.ord a).restrict F = N.ord c ∧
        ∀ q, (G.D a x y q).toReal = c q := by
    have l : x / y ∉ a.carrier := by rwa [pa.carrier]
    obtain ⟨c,e⟩ := IntersectionRules.restrict l
    refine ⟨c,⟨SetLike.coe_injective ?_, IntersectionRules.continuous l e pa.continuous⟩,
      r a c l e, fun q => ?_⟩
    · rw [Pattern.coe_foot,e.carrier,pa.carrier,ht]
    · rw [← e.height, ENNReal.toReal_ofReal (c.nonneg _)]
  have pa := Pattern.profile_bulge hf
  have pb := Pattern.profile_bulge h
  obtain ⟨_,pc,rc,ec⟩ := step pa
  obtain ⟨_,pd,rd,ed⟩ := step pb
  obtain ⟨g,hg,eg⟩ := realize_diff pc pd
  refine ⟨t,g,m.follows_of_diff n m0 pa pb pc pd ?_ eg rc rd, ht,hg,fun q => ?_⟩
  · intro a
    rw [Pattern.bulge_apply,Pattern.bulge_apply]
    exact (posPart_sub_negPart (f a)).symm
  · rw [eg,ec,ed]

end OAI.NumberTheory.Langlands.FundamentalCurve.Marks
