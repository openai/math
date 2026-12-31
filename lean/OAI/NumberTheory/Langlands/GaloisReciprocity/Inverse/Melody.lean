module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.ReverseLimit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Residue
public import OAI.NumberTheory.Langlands.GaloisReciprocity.HeightPack
public import OAI.ArithmeticGeometry.Langlands.PEmbedding
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective

/-!
# Power melodies

Separator after the Table theorem: finite interpolation at all
positive precisions, for the same good set, with uniform span
exponent. Power samples include the zeroth.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

open ArithmeticGeometry.Langlands

open _root_.Filter

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

structure Lit (t : FinPlace F → ℕ → E)
    (v : FinPlace E) (S : Set (FinPlace F)) (r k : ℕ)
    (f : AbsGal F → ResRing v.Comp k) : Prop where
  cyclic (x y) : f (x*y) = f (y*x)
  loc : IsLocallyConstant f
  inertia (w : FinPlace F) (hw : w ∈ S) (x) (g) : g ∈ AbsGal.inertia w.Comp →
    f (x * w.loc.galMap g) = f x
  read (w : FinPlace F) (hw : w ∈ S) (n : ℕ) :
    ∃ x : PitchLocal v, (x : E) = t w n ∧ reduction v k x = f (w.aFrob ^ n)
  bound :
    let T := Submodule.span (ResRing v.Comp k) (Set.range fun y x => f (x*y))
    Finite T ∧ Nat.card T ≤ Nat.card (ResRing v.Comp k) ^ r

def Melody (t : FinPlace F → ℕ → E) : Prop :=
  ∀ v : FinPlace E, ∃ r, ∃ S ∈ (cofinite : Filter (FinPlace F)),
    ∀ k : ℕ, 0 < k → ∃ f, Lit t v S r k f

variable {K : Type} [Group K] [TopologicalSpace K]
    {τ : URep K} {d : ℕ} {good : Nat.Primes → Prop} {h : Nat.Primes → K}

def PackMelody (H : HeightPack τ d good h) : Prop :=
  (∀ᶠ p in cofinite, good p) ∧ ∀ [NumberField H.E],
    Melody (fun (w : FinPlace ℚ) n => H.t w.p n)

open integers

variable {L : Type}
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  {S : Set (FinPlace F)}

private lemma congr_dense [PNT.FrobeniusDensity]
    {t : FinPlace F → ℕ → integers L}
    (hS : S ∈ degreeOne F)
    {f : AbsGal F → integers L} (hf : Fits S t f) (hc : Continuous f)
    {k} {g : AbsGal F → ResRing L k}
    (hg : Fits S (fun w n => reduce L k (t w n)) g)
    (hl : IsLocallyConstant g)
    (x) : reduce L k (f x) = g x := by
  have hd := PNT.FrobeniusDensity.dense_arithmetic hS
  have h := (isLocallyConstant_reduce L k).comp_continuous hc
  refine closure_minimal ?_ (show IsClosed {x | reduce L k (f x) = g x} from
    ⟨(h.prodMk hl) {p | p.1 ≠ p.2}⟩) (hd x)
  rintro _ ⟨w, hw, y, rfl⟩
  change reduce L k (f _) = g _
  rw [hf.central, hg.central, inv_mul_cancel_left]
  change reduce L k (f w.aFrob) = g w.aFrob
  rw [← pow_one w.aFrob, hf.powers w hw 1 one_pos, hg.powers w hw 1 one_pos]

variable {p : ℕ} [Fact p.Prime]

structure Coda (t : FinPlace F → ℕ → E)
    (i : E →+* QpBar p) (f : AbsGal F → QpBar p) : Prop where
  cyclic (x y) : f (x*y) = f (y*x)
  continuous : Continuous f
  rank : ∃ r : ℕ, Module.rank (QpBar p)
    (Submodule.span (QpBar p) (Set.range fun y x => f (x*y))) ≤ r
  inertia : ∀ᶠ w : FinPlace F in cofinite, ∀ x g, g ∈ AbsGal.inertia w.Comp →
    f (x * w.loc.galMap g) = f x
  powers : ∀ᶠ w : FinPlace F in cofinite, ∀ n : ℕ, f (w.aFrob ^ n) = i (t w n)

lemma Melody.coda [PNT.FrobeniusDensity] {t : FinPlace F → ℕ → E}
    (h : Melody t) (i : E →+* QpBar p) : ∃ f, Coda t i f := by
  classical
  refine pEmbedding_induction i (fun v j => ?_)
  obtain ⟨r, S, hS, he⟩ := h v
  let a (w n) : PitchLocal v := if h : t w n ∈ PitchLocal v then ⟨_, h⟩ else 0
  have ha (w n) (x : PitchLocal v) (hx : (x : E) = t w n) : a w n = x := by
    have h : t w n ∈ PitchLocal v := hx ▸ x.property
    exact (dite_eq_left h).trans (Subtype.ext hx.symm)
  let b w n := toLocal v (a w n)
  have hr {k g} (hg : Lit t v S r k g) w (hw : w ∈ S) n :
      g (w.aFrob ^ n) = reduce v.Comp k (b w n) := by
    obtain ⟨x, hx, hy⟩ := hg.read w hw n
    unfold b
    rw [ha w n x hx]
    exact hy.symm
  have hgfit {k g} (hg : Lit t v S r k g) :
      Fits S (fun w n => reduce v.Comp k (b w n)) g :=
    ⟨hg.cyclic, hg.inertia, fun w hw n _ => hr hg w hw n⟩
  have approx : ∀ᶠ k in atTop, Approx S b (RingHom.id _) r k := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    obtain ⟨g, hg⟩ := he k hk
    exact ⟨g, hg.loc, hgfit hg, hg.bound⟩
  have hs := degreeOne_le_cofinite hS
  obtain ⟨f, hf⟩ := reverse_limit b (RingHom.id _) r hs
    Function.injective_id continuous_id approx.frequently
  let J := j.1.comp (integers v.Comp).subtype
  refine ⟨J ∘ f, (fun x y => congrArg J (hf.central x y)),
    j.2.continuous.comp (continuous_subtype_val.comp hf.continuous),
    ⟨r, hf.rank J⟩, ?_, ?_⟩
  · filter_upwards [hS] with w hw x g hg
    exact congrArg J (hf.inertia w hw x g hg)
  · filter_upwards [hS] with w hw n
    have hz : f (w.aFrob ^ n) = b w n := by
      apply eq_of_reduce_eq
      intro k hk
      obtain ⟨g, hg⟩ := he k hk
      exact (congr_dense hs hf.toFits hf.continuous (hgfit hg) hg.loc _).trans
        (hr hg w hw n)
    obtain ⟨g, hg⟩ := he 1 one_pos
    obtain ⟨x, hx, -⟩ := hg.read w hw n
    rw [Function.comp_apply, hz]
    unfold b
    rw [ha w n x hx, ← hx]; rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
