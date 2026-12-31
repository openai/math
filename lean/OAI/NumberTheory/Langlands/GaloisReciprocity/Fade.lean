module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.League
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Mix
import OAI.NumberTheory.Langlands.GaloisReciprocity.Catalog.CatalogMax

/-!
# Averaging screen translates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open Filter ArithmeticIntersections.Blend
open scoped Topology

variable {L : ℝ} {t : Terrain} {σ : Roster} {f : Fixture L}

/-- Positive mean on ℝ; invariant on bounded functions which have a value. -/
structure Luster extends Mix ℝ where
  one : mass = 1
  shift {f : ℝ → ℝ} {c K : ℝ} :
    has f c → (∀ u, |f u| ≤ K) → ∀ t : ℝ, has (fun u => f (u+t)) c

def Luster.Fade (m : Luster) (p q : FilmScreen σ t L) : Prop :=
  ∀ e B d, 0 < d → m.has (fun u => p e (Terrain.Frame.slide B u) d) (q e B d)

namespace Glow

abbrev Avg := (ℝ → ℝ) → ℝ

inductive Fin : Avg → Prop
  | point (x : ℝ) : Fin (fun f => f x)
  | half {a b} : Fin a → Fin b → Fin (fun f => (a f + b f)/2)

namespace Fin
variable {a : Avg} (h : Fin a)
include h

lemma const (x : ℝ) : a (fun _ => x) = x := by
  induction h with
  | point => rfl
  | half _ _ h k => dsimp only; rw [h,k]; ring

lemma mono : Monotone a := by
  intro f g hfg
  induction h with
  | point => exact hfg _
  | half _ _ h k => exact div_le_div_of_nonneg_right (add_le_add h k) (by norm_num)


lemma add (f g : ℝ → ℝ) : a (fun u => f u + g u) = a f + a g := by
  induction h with
  | point => rfl
  | half _ _ h k => dsimp only; rw [h,k]; ring

lemma mul (f : ℝ → ℝ) (c : ℝ) : a (fun u => f u * c) = a f * c := by
  induction h with
  | point => rfl
  | half _ _ h k => dsimp only; rw [h,k]; ring

lemma bound {f : ℝ → ℝ} {K} (hf : ∀ u, |f u| ≤ K) : |a f| ≤ K :=
  abs_le.mpr ⟨(h.const _).symm.le.trans (h.mono (fun u => (abs_le.mp (hf u)).1)),
    (h.mono (fun u => (abs_le.mp (hf u)).2)).trans (h.const _).le⟩

end Fin

def shift (a : Avg) (x : ℝ) (f : ℝ → ℝ) : ℝ := a (fun u => f (u+x))

lemma Fin.shift {a : Avg} (h : Fin a) (x : ℝ) : Fin (shift a x) := by
  induction h with
  | point => exact .point _
  | half _ _ h k => exact .half h k

def Even (a : Avg) (x : ℝ) (m : ℕ) : Prop :=
  ∀ f K, (∀ u, |f u| ≤ K) → |shift a x f - a f| ≤ 2*K / 2^m

def smear (a : Avg) (x : ℝ) : ℕ → Avg
  | 0 => a
  | m+1 => fun f => (smear a x m f + shift (smear a x m) (2^m*x) f)/2

lemma Fin.smear {a : Avg} (h : Fin a) (x : ℝ) (m : ℕ) : Fin (smear a x m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact .half ih (ih.shift _)

lemma swap (a : Avg) (f : ℝ → ℝ) (x y : ℝ) :
    shift a y (fun u => f (u+x)) = shift a x (fun u => f (u+y)) :=
  congrArg a (funext fun u => congrArg f (add_right_comm u y x))

lemma Even.smear {a : Avg} {x m} (h : Even a x m) (y : ℝ) (n : ℕ) :
    Even (smear a y n) x m := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro f K hK
    let b := Glow.smear a y n
    let z := 2^n*y
    let g := fun u => f (u+z)
    have h₁ := abs_le.mp (show |shift b x f - b f| ≤ _ from ih f K hK)
    have h₂ := abs_le.mp (show |shift b x g - b g| ≤ _ from ih g K (fun u => hK _))
    change |(shift b x f + shift b z (fun u => f (u+x)))/2 - (b f + b g)/2| ≤ _
    rw [swap]
    change |(shift b x f + shift b x g)/2 - _| ≤ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma smear_diff (a : Avg) (x : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    (shift (smear a x n) x f - smear a x n f) * 2^n =
      shift a (2^n*x) f - a f := by
  induction n generalizing f with
  | zero => simp [smear]
  | succ n ih =>
    let b := smear a x n
    let z := 2^n*x
    let g := fun u => f (u+z)
    have he : shift a (2^(n+1)*x) f = shift a z g :=
      congrArg a (funext fun u => congrArg f (show u + _ = u+z+z by unfold z; ring))
    rw [he,pow_succ]
    change ((shift b x f + shift b z (fun u => f (u+x)))/2 - (b f + b g)/2) * _ = _
    rw [swap]
    have h₁ : (shift b x f - b f)*2^n = a g - a f := ih f
    have h₂ : (shift b x g - b g)*2^n = shift a z g - a g := ih g
    change ((shift b x f + shift b x g)/2 - _) * _ = _
    linear_combination h₁ + h₂

lemma exists_even (s : Finset ℝ) (m : ℕ) :
    ∃ a, Fin a ∧ ∀ x ∈ s, Even a x m := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, .point 0, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨a,h,k⟩ := ih
    refine ⟨_, h.smear x m, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · intro f K hK
      rw [le_div_iff₀ (by positivity), show ∀ r : ℝ, |r| * 2^m = |r * 2^m| by
          intro r; rw [abs_mul,abs_of_pos (show 0 < (2:ℝ)^m by positivity)], smear_diff]
      have h₁ := abs_le.mp ((h.shift (2^m*y)).bound hK)
      have h₂ := abs_le.mp (h.bound hK)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact (k y hy).smear _ _

def mean {I : Type} (U : UFrame I) {a : I → Avg} (h : ∀ i, Fin (a i)) : Mix ℝ where
  support := ⊤
  mass := 1
  has f c := Tendsto (fun i => a i f) U.f (𝓝 c)
  const x := by
    rw [one_mul]
    exact tendsto_const_nhds.congr (fun i => ((h i).const x).symm)
  add hf hg := (hf.add hg).congr fun i => ((h i).add _ _).symm
  mul hf c := (hf.mul tendsto_const_nhds).congr fun i => ((h i).mul _ c).symm
  le hf hg hl := le_of_tendsto_of_tendsto hf hg
    (Eventually.of_forall fun i => (h i).mono (eventually_top.mp hl))
  congr hf he := (funext (eventually_top.mp he)) ▸ hf

lemma invariant {I : Type} (U : UFrame I) {a : I → Avg} (h : ∀ i, Fin (a i))
    {n : I → ℕ} (hn : Tendsto n U.f atTop)
    (he : ∀ x, ∀ᶠ i in U.f, Even (a i) x (n i)) :
    ∃ m : Luster, m.toMix = mean U h := by
  refine ⟨⟨mean U h,rfl,?_⟩, rfl⟩
  intro f c K hf hK x
  have hlim : Tendsto (fun i => 2*K / 2^(n i)) U.f (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hn)
  have hz : Tendsto (fun i => shift (a i) x f - a i f) U.f (𝓝 0) :=
    squeeze_zero_norm' ((he x).mono fun i hi => by
      rw [Real.norm_eq_abs]; exact hi f K hK) hlim
  change Tendsto (fun i => a i f) U.f (𝓝 c) at hf
  change Tendsto (fun i => shift (a i) x f) U.f (𝓝 c)
  simpa using hz.add hf

lemma film {v : Venue f} (s : Studio f t) (x : Film v σ t) (hx : x.Hot)
    {a} (h : Fin a) :
    ∃ y : Film v σ t, y.Hot ∧ x.Record ⊆ y.Record ∧
      ∀ e B d, 0 < d → y.profile e B d = a (fun u => x.profile e (Terrain.Frame.slide B u) d) := by
  induction h with
  | point u => exact s.slide x hx u
  | half _ _ ha hb =>
    obtain ⟨ya,hya,xa,pa⟩ := ha
    obtain ⟨yb,hyb,xb,pb⟩ := hb
    obtain ⟨za,hza,ra,ma,qa⟩ := s.amplify _ hya one_pos
    obtain ⟨zb,hzb,rb,mb,qb⟩ := s.amplify _ hyb one_pos
    obtain ⟨z,hz,r,m,q⟩ := s.pair za zb hza hzb
    refine ⟨_,hz,fun _ hp => r ⟨ra (xa hp),rb (xb hp)⟩, ?_⟩
    intro e B d hd
    specialize q e B d hd
    rw [m,ma,mb,qa _ _ _ hd,qb _ _ _ hd,pa _ _ _ hd,pb _ _ _ hd] at q
    dsimp only; linarith

end Glow

theorem Studio.fade (s : Studio f t) (v : Venue f) :
    ∃ (m : Luster) (w : Venue f), Replay t v w ∧
      ∀ {σ} (x : Film v σ t), x.Hot →
      ∃ y : Film w σ t, y.Hot ∧ x.Record ⊆ y.Record ∧ y.mass = 1 ∧
        m.Fade x.profile y.profile := by
  obtain ⟨U,_,hu⟩ := Catalog.cofinal_frame (Finset ℝ × ℕ)
  choose a ha he using fun i : ℕ × (Finset ℝ × ℕ) => Glow.exists_even i.2.1 i.2.2
  have hn : Tendsto (fun i => i.2.2) U.f atTop := by
    refine tendsto_atTop.2 fun n => ?_
    exact (hu.eventually (eventually_ge_atTop (∅,n))).mono fun i hi => hi.2
  obtain ⟨m,hm⟩ := Glow.invariant U ha hn (fun x =>
    (hu.eventually (eventually_ge_atTop ({x},0))).mono fun i hi =>
      he i x (hi.1 (Finset.mem_singleton_self x)))
  obtain ⟨w,h⟩ := s.limit U (fun _ => v)
  refine ⟨m,w,?_⟩
  apply (show ∀ {p q : Prop}, (q → p) → q → p ∧ q from fun f b => ⟨f b,b⟩)
  · intro g σ x hx
    obtain ⟨y,hy,r,_⟩ := g x hx
    exact ⟨y,hy,r⟩
  intro σ x hx
  choose y hy r ey using fun i => Glow.film s x hx (ha i)
  have hp : x.Record ⊆ {p | ∀ᶠ i in U.f, p ∈ (y i).Record} :=
    fun _ p => Eventually.of_forall fun i => r i p
  obtain ⟨z,hz,zr,zp⟩ := h y (Eventually.of_forall hy)
    (fun b ε hε => (x.funded hx b ε hε).imp fun _ xa => hp xa)
  obtain ⟨Z,hZ,rZ,mZ,pZ⟩ := s.amplify z hz one_pos
  refine ⟨Z,hZ,(hp.trans zr).trans rZ, mZ, ?_⟩
  intro e B d hd
  rw [pZ _ _ _ hd, hm]
  exact (zp e B d hd).congr fun i => ey i e B d hd

end OAI.NumberTheory.Langlands.GaloisReciprocity
