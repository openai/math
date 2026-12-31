module

public import OAI.NumberTheory.Langlands.PureStructure
import OAI.NumberTheory.Langlands.WD.Exact
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Splitting extensions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

open Function

variable {A B C : WD k W} {X : FRep k W}

private theorem force_fil_aux (f : X.Hom A.r) (n : ℤ)
    (h : ∀ j, n < j → Subsingleton (X.Hom (A.gr j)))
    (j : ℤ) (hf : ∀ x, f x ∈ A.fil j) : ∀ x, f x ∈ A.fil n := by
  rcases le_or_gt j n with hle | hj
  · exact fun x => A.monotone_fil hle (hf x)
  apply force_fil_aux f n h (j-1)
  let u := f.codRestrict (A.filSub j) hf
  let v : X.Hom (A.gr j) := (A.mkGr j).comp u
  intro x
  apply (A.mkGr_eq_zero (u x)).mp
  change v x = _
  rw [(h j hj).allEq v 0]; rfl
termination_by (j-n).toNat

theorem force_fil (f : X.Hom A.r) (n : ℤ)
    (h : ∀ j, n < j → Subsingleton (X.Hom (A.gr j))) (x : X) : f x ∈ A.fil n :=
  force_fil_aux f n h _ (by intro y; rw [A.fil_high le_rfl]; trivial) x

theorem force_range (f : X.Hom A.r) (n : ℕ)
    (h : ∀ j, -(n:ℤ) < j → Subsingleton (X.Hom (A.gr j))) (x : X) :
    ∃ y, (A.N ^ n) y = f x := by
  have hf := force_fil f _ h x

  rw [fil_eq, show -(n:ℤ) = n - 2*n by omega, ← Jordan.map_fil le_rfl] at hf
  obtain ⟨y, _, hy⟩ := hf
  exact ⟨y, hy⟩

namespace ShortExact
variable {i : A.Hom B} {p : B.Hom C}

theorem factor_left_weil (e : ShortExact i p) (f : X.Hom B.r) (hf : ∀ x, p (f x) = 0) :
    ∃ u : X.Hom A.r, ∀ x, i (u x) = f x := by
  let v := f.codRestrict i.r.range fun x => (e.exact _).mp (hf x)
  let E := i.r.equivRange e.injective
  refine ⟨E.symm.toIntertwiningMap.comp v, fun x => ?_⟩
  have hv := congrArg Subtype.val (E.toLinearEquiv.apply_symm_apply (v x))
  exact hv

theorem lift_kerPow (e : ShortExact i p) (hb : B.Fss)
    (n : ℕ) (f : X.Hom (C.kerPowRep n))
    (h : ∀ j, -(n:ℤ) < j → Subsingleton ((X.tateWeil n).Hom (A.gr j))) :
    ∃ g : X.Hom (B.kerPowRep n), ∀ x, p (g x).val = (f x).val := by
  -- First lift as a Weil map.
  obtain ⟨s, hs⟩ := hb.semisimple.exists_rightInverse p.r e.surjective
  let u : X.Hom B.r := s.comp ((C.r.subtype _).comp f)
  have hu (x) : p (u x) = (f x).val := hs _
  -- Obstruction.
  let z : (X.tateWeil n).Hom B.r := (B.monodromy n).r.comp (u.tateWeil n)
  obtain ⟨v, hv⟩ := e.factor_left_weil z (by
    intro x
    change p ((B.N ^ n) (u x)) = _
    rw [p.map_N_pow, hu]
    exact (f x).property)
  -- Correct pointwise.
  let t := p.mapKerPow n
  have hf (x : X) : f x ∈ t.range := by
    obtain ⟨y, hy⟩ := force_range v n h x
    have hk : u x - i y ∈ B.kerPow n := by
      change (B.N ^ n) (u x - i y) = 0
      rw [map_sub, ← i.map_N_pow, hy, hv, sub_eq_zero]; rfl
    refine ⟨⟨_, hk⟩, Subtype.ext ?_⟩
    change p (u x - i y) = (f x).val
    rw [map_sub, hu, e.zero, sub_zero]
  -- Choose a corrected lift equivariantly.
  have hk : (B.kerPowRep n).Semisimple := hb.semisimple.sub _
  obtain ⟨r, hr⟩ := hk.exists_rightInverse t.rangeRestrict t.rangeRestrict_surjective
  let f' := f.codRestrict _ hf
  refine ⟨r.comp f', fun x => ?_⟩
  have eq := congrArg (fun y => y.val.val) (hr (f' x))
  exact eq

end ShortExact

/-- No obstruction to splitting, by grades. -/
def Vanishing (A C : WD k W) : Prop :=
  ∀ (m : ℕ) (j : ℤ), -(↑(m+1 : ℕ):ℤ) < j →
    Subsingleton (((C.top m).tateWeil (m+1 : ℕ)).Hom (A.gr j))

namespace Vanishing
variable {i : A.Hom B} {p : B.Hom C}

theorem of_pi {ι : Type} [Finite ι] {D : ι → WD k W}
    (he : A.Iso (pi D)) (h : ∀ i, Vanishing (D i) C) : Vanishing A C := by
  intro m j hj
  obtain ⟨e⟩ := (he.gr j).trans (gr_pi D j)
  refine ⟨fun f g => DFunLike.ext _ _ fun x => e.toLinearEquiv.injective (funext fun i => ?_)⟩
  let t := (FRep.proj _ i).comp e.toIntertwiningMap
  exact DFunLike.congr_fun ((h i m j hj).allEq (t.comp f) (t.comp g)) x

theorem exists_section (h : Vanishing A C) (e : ShortExact i p)
    (hb : B.Fss) (hc : C.Split) : ∃ s : C.Hom B, RightInverse s p := by
  obtain ⟨l⟩ := hc.lifts
  choose g hg using fun m => e.lift_kerPow hb _ (l.s m) (h m)
  obtain ⟨s, hs, -⟩ := l.existsUnique_hom g
  have eq : p.comp s = Hom.id C := by
    refine l.hom_ext fun m x => ?_
    rw [Hom.comp_apply, hs, hg]
    rfl
  exact ⟨s, fun x => DFunLike.congr_fun eq x⟩

theorem fss_iso (h : Vanishing A.fss C.fss) (e : A.SES B C) :
    B.fss.Iso (A.fss.prod C.fss) := by
  obtain ⟨_, _, e⟩ := e.fss
  obtain ⟨s, hs⟩ := h.exists_section e B.fss_fss C.split_fss
  exact e.iso_of_section s hs

theorem existsUnique_section (h : Vanishing A.fss C.fss) (e : ShortExact i p)
    (hv : Subsingleton (C.fss.Hom A.fss)) : ∃! s : C.Hom B, RightInverse s p := by
  obtain ⟨s, hs⟩ := h.exists_section e.fss B.fss_fss C.split_fss
  have hu : s.comp C.U.fss = B.U.fss.comp s := by
    apply e.fss.unique_left hv
    intro x
    rw [Hom.comp_apply, hs]
    exact ((p.semiconj_U (s x)).trans (congrArg C.U (hs x))).symm
  let s' := Hom.ofFss s (fun x => DFunLike.congr_fun hu x)
  refine ⟨s', hs, fun t ht => Hom.ext (fun x => ?_)⟩
  have eq : t.fss = s := e.fss.unique_left hv (fun x => (ht x).trans (hs x).symm)
  exact DFunLike.congr_fun eq x

end Vanishing


variable [IsAlgClosed k] {s : Scale k} {w v : ℝ}

theorem PureFor.vanishing (ha : A.PureFor s v) (hc : C.PureFor s w)
    (hv : v < w + 2) : Vanishing A C := by
  intro m j hj
  apply ((hc.top m).tateWeil _).subsingleton_hom (ha.gr j)
  have hm : -(m:ℤ) ≤ j := by omega
  have hm' : -(m:ℝ) ≤ j := by exact_mod_cast hm
  push_cast
  exact ne_of_gt (by linarith)

namespace PureStructure

theorem existsUnique_section {i : A.Hom B} {p : B.Hom C} (e : ShortExact i p)
    (ha : A.PureFor s v) (hc : C.PureFor s w) (hw : w < v) (hv : v < w + 2) :
    ∃! f : C.Hom B, RightInverse f p :=
  (ha.fss.vanishing hc.fss hv).existsUnique_section e (subsingleton_hom hc.fss ha.fss hw)

theorem fss_iso_prod (e : A.SES B C) (ha : A.PureFor s v) (hc : C.PureFor s w)
    (hv : v < w + 2) : B.fss.Iso (A.fss.prod C.fss) :=
  (ha.fss.vanishing hc.fss hv).fss_iso e

theorem pureFor_extension (e : A.SES B C) (ha : A.PureFor s w) (hc : C.PureFor s w) :
    B.PureFor s w := by
  rw [← pureFor_fss, (fss_iso_prod e ha hc (by linarith)).pureFor_iff, pureFor_prod]
  exact ⟨ha.fss, hc.fss⟩


theorem fss_iso_pi {n : ℕ} (D : Fin (n+1) → WD k W) (A : Fin n → WD k W)
    (s : Scale k) (w : Fin n → ℝ)
    (h0 : (D 0).Iso 0) (he : ∀ i, (D i.castSucc).SES (D i.succ) (A i))
    (h : ∀ i, (A i).PureFor s (w i)) (hw : ∀ i j, i < j → w i < w j + 2) :
    (D (Fin.last n)).fss.Iso (pi fun i => (A i).fss) := by
  induction n with
  | zero =>
      apply h0.fss.trans
      rw [fss_zero, ← cl_eq_iff, cl_pi, cl_zero, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
      have hD : (D (Fin.last n).castSucc).fss.Iso (pi fun i : Fin n => (A i.castSucc).fss) :=
        ih (fun i => D i.castSucc) (fun i => A i.castSucc) (fun i => w i.castSucc)
          h0 (fun i => he i.castSucc) (fun i => h i.castSucc) (fun i j hij => hw _ _ hij)
      have hv := Vanishing.of_pi hD (fun i => (h i.castSucc).fss.vanishing (h (Fin.last n)).fss
        (hw _ _ (Fin.castSucc_lt_last i)))
      apply (hv.fss_iso (he (Fin.last n))).trans
      rw [← cl_eq_iff, cl_pi, Fin.sum_univ_castSucc, cl_prod, hD.cl, cl_pi]

end PureStructure

end OAI.NumberTheory.Langlands.WD
