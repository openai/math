module

public import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbStep
import OAI.NumberTheory.Transcendence.Geo.TopSite.Acyclic

/-!
# Godement exactness for quasi-coherent modules on affines

Here we prove the exactness on single abelian Godement columns. For
each cocycle, choosing local primitives and inducting by binary covers
shows that it admits a primitive. The base case uses the affine-model
calculation of decomposition on binary basic covers.

This file works with an explicit `AffineModel`; see also the
`AcyclicOn` results for scheme affine opens.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC

open CategoryTheory

variable {X : Type} [TopologicalSpace X]

namespace Primitive

/-! ### Local primitives by the sky contraction -/

open Cx.Semi

section

variable {S : Site} {A : AbSh S} {U : Sh S}

lemma δ_eval {n : ℕ} (s : A.Cell U n) (p : S.pt) (x : U p) :
    A.δ U n s p x = alt (fun a => (A.coface a).app p (s p x)) := by
  rw [AbSh.δ_apply]
  let e : A.Cell U (n+1) →+ (A.step (n+1)).stalk p := ⟨⟨fun t => t p x, rfl⟩, fun _ _ => rfl⟩
  exact map_alt e _

lemma extract_cycle {n : ℕ} {s : A.Cell U (n+1)} (hs : A.δ U (n+1) s = 0)
    (p : S.pt) (x : U p) :
    ∃ t, alt (fun a : Fin (n+2) => (A.coface a).app p t) = s p x := by
  have h := δ_eval s p x
  rw [hs, alt_succ, AbSh.coface_zero] at h
  let ex (m : ℕ) : (A.step (m+1)).stalk p →+ (A.step m).stalk p :=
    show Site.G (fun q => (A.step m).stalk q) p →+ (A.step m).stalk p from Site.G.extractAddHom
  have h' := congrArg (ex (n+1)) (sub_eq_zero.mp h.symm)
  rw [map_alt] at h'
  refine ⟨ex n (s p x), Eq.symm ?_⟩
  refine ((A.step (n+1)).sheets.extract_coact p _).symm.trans (h'.trans ?_)
  refine alt_congr fun a => ?_
  rw [AbSh.coface_succ]
  exact Site.G.extract_map (fun q => (A.coface a).app q) _

end

/-! ### Columns on opens, gluing of primitives -/

variable (F : AbSh (TopSite X))

abbrev Col (U : Opens X) (n : ℕ) := F.Cell ((TopSite X).yon U) n

def d (U : Opens X) (n : ℕ) : Col F U n →+ Col F U (n+1) := F.δ _ n

variable {F} {U V W : Opens X} {n : ℕ}

lemma dd (t : Col F U n) : d F U (n+1) (d F U n t) = 0 :=
  F.δ_δ _ n t

def res (h : V ≤ U) : Col F U n →+ Col F V n :=
  (F.step n).res ((TopSite X).yonMap (homOfLE h))

lemma d_res (h : V ≤ U) (t : Col F U n) : d F V n (res h t) = res h (d F U n t) :=
  F.δ_res _ n t

lemma surjective_res (h : V ≤ U) : Surjective (res (F := F) (n := n) h) :=
  F.flatCx.res_step_surj n ((TopSite X).yonMap (homOfLE h))
    (by rintro _ ⟨⟩ ⟨⟩ _; rfl) 0

def Has (s : Col F U (n+1)) (V : Opens X) : Prop :=
  ∃ (h : V ≤ U), ∃ t, d F V n t = res h s


variable {s : Col F U (n+1)}

lemma has_empty : Has s ⊥ :=
  ⟨bot_le, 0, AbSh.sectionsOn_ext (fun _ hx => hx.down.elim)⟩

lemma Has.mono (hs : Has s V) (h : W ≤ V) : Has s W := by
  obtain ⟨le,t,e⟩ := hs
  exact ⟨h.trans le, res h t, (d_res _ _).trans <| congrArg (res h) e⟩

lemma has_local (hs : d F U (n+1) s = 0) (x : X) (hx : x ∈ U) :
    ∃ V, x ∈ V ∧ Has s V := by
  obtain ⟨t,ht⟩ := extract_cycle hs x ⟨hx⟩
  obtain ⟨V,hv,i,-,v,rfl⟩ := (F.step n).sheets.exists_sec_over (U := U) ⟨hx⟩ t
  obtain ⟨W,hw,j,-,e⟩ := Sheets.local_res_eq hv (d F V n v)
    (res (leOfHom i) s) ((δ_eval (show Col F V n from v) x hv).trans ht)
  exact ⟨W, hw.down, (leOfHom j).trans (leOfHom i), res (leOfHom j) v,
    (d_res _ _).trans e⟩

def Splits (F : AbSh (TopSite X)) (n : ℕ) (V W : Opens X) : Prop :=
  ∀ t : Col F (V ⊓ W) n, d F _ _ t = 0 → ∃ v w,
    d F V n v = 0 ∧ d F W n w = 0 ∧ t = res inf_le_left v + res inf_le_right w

lemma Has.sup (hv : Has s V) (hw : Has s W) (split : Splits F n V W) : Has s (V ⊔ W) := by
  obtain ⟨i,v,hv⟩ := hv
  obtain ⟨j,w,hw⟩ := hw
  obtain ⟨v',w',dv,dw,e⟩ := split (res inf_le_left v - res inf_le_right w) (by
    rw [map_sub, d_res, d_res, hv, hw, sub_eq_zero]; rfl)
  have hi : res (V := V ⊓ W) inf_le_left (v-v') = res inf_le_right (w+w') := by
    rw [map_sub, map_add]
    exact sub_eq_iff_eq_add.mpr <| by rw [sub_eq_iff_eq_add.mp e]; abel
  obtain ⟨t,tv,tw⟩ := Sheets.glue_two (v-v') (w+w')
    (fun x a b => congrArg (fun s => s x ⟨a,b⟩) hi)
  refine ⟨sup_le i j,t,AbSh.sectionsOn_ext ?_⟩
  have h₁ : res (V := V) le_sup_left (d F _ n t) = res i s := by
    erw [← d_res, show res _ t = _ from tv, map_sub, hv, dv, sub_zero]
  have h₂ : res (V := W) le_sup_right (d F _ n t) = res j s := by
    erw [← d_res, show res _ t = _ from tw, map_add, hw, dw, add_zero]
  rintro x ⟨hx|hx⟩
  · exact congrArg (fun s => s x ⟨hx⟩) h₁
  · exact congrArg (fun s => s x ⟨hx⟩) h₂

lemma splits_succ (he : Exact (d F (V ⊓ W) n) (d F (V ⊓ W) (n+1))) :
    Splits F (n+1) V W := by
  intro t ht
  obtain ⟨t, rfl⟩ := (he t).mp ht
  obtain ⟨v, rfl⟩ := surjective_res inf_le_left t
  exact ⟨d F V n v, 0, dd v, map_zero _, by rw [map_zero, add_zero, d_res]⟩

/-! ### Basic opens of a spectrum -/

variable {A : Type*} [CommRing A]
variable {p : X ≃ₜ PrimeSpectrum A}

lemma exact_of_split
    (split : ∀ a b c, basic p a = basic p b ⊔ basic p c →
      Splits F n (basic p b) (basic p c))
    (a : A) :
    Exact (d F (basic p a) n) (d F (basic p a) (n+1)) := by
  intro t
  constructor
  · intro ht
    obtain ⟨_,s,hs⟩ := basic_binary p (Has t) (a := a) has_empty
      (fun _ _ le h => h.mono le)
      (fun a b c e hb hc => by rw [e]; exact hb.sup hc (split _ _ _ e))
      (fun x hx => by
        obtain ⟨V,hv,ht⟩ := has_local ht x hx
        obtain ⟨b,hb,i⟩ := exists_basic p (V.isOpen.mem_nhds hv)
        exact ⟨b,hb,ht.mono i⟩)
    exact ⟨s,hs⟩
  · rintro ⟨s,rfl⟩
    exact dd _

variable {D : Type*} [AddCommGroup D] [Module A D]
variable [∀ x, Module A (F.stalk x)] {i : ∀ x, D →ₗ[A] F.stalk x}

lemma split_zero (h : AffineModel p F.sheets i)
    (a b c : A) (e : basic p a = basic p b ⊔ basic p c) :
    Splits F 0 (basic p b) (basic p c) := by
  intro t ht
  obtain ⟨s,rfl⟩ := (F.exact_aug _ _).mp ht
  obtain ⟨u,v,hu,hv,hs⟩ := h.decompose e (s := s.extend)
    (by rw [basic_mul]; exact s.regOn_extend)
  rw [basic_mul] at hs
  let su := F.sheets.mkSec _ hu.good
  let sv := F.sheets.mkSec _ hv.good
  have se : s = su.res (homOfLE inf_le_left) + sv.res (homOfLE inf_le_right) := by
    ext x hx
    exact (s.extend_of_mem hx.down).symm.trans (hs x hx.down)
  refine ⟨F.aug _ su,F.aug _ sv,F.δ_aug _ _,F.δ_aug _ _,?_⟩
  exact (congrArg (F.aug _) se).trans (map_add (F.aug _) _ _)

lemma exact_affine (h : AffineModel p F.sheets i) (n : ℕ) (a : A) :
    Exact (d F (basic p a) n) (d F (basic p a) (n+1)) := by
  induction n generalizing a with
  | zero => exact exact_of_split (split_zero h) a
  | succ n ih =>
    exact exact_of_split (fun _ _ _ _ => splits_succ (by rw [← basic_mul]; exact ih _)) a

end Primitive
end QC
end OAI.NumberTheory.Transcendence
