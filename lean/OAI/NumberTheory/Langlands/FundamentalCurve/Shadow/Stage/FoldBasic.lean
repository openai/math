module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ShadowFold

/-! # Fold calculus -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
open scoped Classical

variable {k W : Type} [CommRing k] {P : Pool W} {M : Type} {m : M → Model k P}
variable {B : Stage m}

/-- A row placement is a fold. -/
def rowFold (B : Stage m) (p : B.Rows) : B.Fold where
  row := p
  atModel a := (m a).move (B.rowMove p)
  inj _ := Model.move_injective _ _
  supp := by
    intro a s x h
    have he : s.map (B.rowMove p).emb = s.image p := Finset.map_eq_image ..
    rw [← he]
    exact (m a).move_mem _ h
  obs := by
    intro s x h
    have he : s.map p.emb = s.image p := Finset.map_eq_image ..
    rw [← he]
    exact B.rowMap_mem h.chart_mem p
  refine q :=
    ⟨1,p*q,fun a x => by
      rw [mul_one]
      exact ((m a).move_mul (B.rowMove p) (B.rowMove q) _).symm⟩

@[simp] theorem rowFold_map (p : B.Rows) (x) : (B.rowFold p).map x = B.rowMap p x := rfl

@[simp] theorem rowFold_total (p : B.Rows) (x) : (B.rowFold p).total x = B.rowAct p x := rfl

namespace Fold

def comp (g f : B.Fold) : B.Fold where
  row := g.row ∘ f.row
  atModel a := (g.atModel a).comp (f.atModel a)
  inj a := (g.inj a).comp (f.inj a)
  supp h := by rw [← Finset.image_image]; exact g.supp (f.supp h)
  obs h := by rw [← Finset.image_image]; exact g.obs (f.obs h)
  refine p := by
    obtain ⟨q,r,hf⟩ := f.refine p
    obtain ⟨s,t,hg⟩ := g.refine r
    refine ⟨q*s,t,fun a x => ?_⟩
    have step (u v : B.Rows) := show (m a).move (B.rowMove (u*v)) x = _ from
      (m a).move_mul (B.rowMove u) (B.rowMove v) x
    rw [AlgHom.comp_apply, ← mul_assoc, step, hf, ← step, hg]

@[simp] theorem comp_map (g f : B.Fold) (x) : (g.comp f).map x = g.map (f.map x) := rfl

@[simp] theorem comp_total (g f : B.Fold) (x) : (g.comp f).total x = g.total (f.total x) := rfl

variable {f : B.Fold} {J : Set P.I}

theorem Fixes.map (h : f.Fixes J) {s x} (hx : x ∈ B.word s) (hs : ↑s ⊆ J) :
    f.map x = x := Chart.ext fun _ => h.fixed hs (Obs.supp hx _)

theorem Fixes.map_rowMap (h : f.Fixes J) (p : B.Rows) (hp : Set.range p ⊆ J) (x) :
    f.map (B.rowMap p x) = B.rowMap p x := by
  obtain ⟨s,hx⟩ := x.cover
  refine h.map (B.rowMap_mem hx p) ?_
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  exact hp ⟨j,rfl⟩

theorem Carries_joint {A} (h : f.Carries A) : B.Joint (f.total '' A.alg) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨s,hxs⟩ := mem_env_iff.mp (A.safe hx)
    exact (h hx hxs).mem_env
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact (A.commute hx hy).map _

def Carries.state {A} (h : f.Carries A) : B.State := (Carries_joint h).span

def Carries.map {A} (h : f.Carries A) : A.R →ₐ[k] h.state.R :=
  (f.total.comp A.values).codRestrict _ fun x =>
    (Carries_joint h).subset_span ⟨_,x.2,rfl⟩

@[simp] theorem Carries.values_map {A} (h : f.Carries A) (x : A.R) :
    h.state.values (h.map x) = f.total (A.values x) := rfl

@[simp] theorem Carries.map_incl {A} (h : f.Carries A) (x) :
    h.map (A.incl x) = h.state.incl (f.map x) := rfl

theorem Carries.map_mem {A} (h : f.Carries A) {s x} (hx : x ∈ A.word s) :
    h.map x ∈ h.state.word (s.image f.row) := h x.2 hx


theorem Returns.subset_comap {A I} (h : f.Returns A I) :
    (A.cut I).alg ≤ B.chartAlg.comap f.total :=
  Algebra.adjoin_le (Set.union_subset
    (by
      rintro x ⟨s,hx⟩
      exact ⟨_, f.obs_total hx⟩)
    (by
      rintro x ⟨hx,s,hs,hxs⟩
      exact ⟨_, h hx hxs hs⟩))

/-- Back to the chart, on a whole state restricted to I. This
includes the original chart. -/
def Returns.map {A I} (h : f.Returns A I) : (A.cut I).R →ₐ[k] B.Chart :=
  (f.total.comp (A.cut I).values).codRestrict B.chartAlg fun x =>
    h.subset_comap x.2

@[simp] theorem Returns.values_map {A I} (h : f.Returns A I) (x) :
    B.values (h.map x) = f.total ((A.cut I).values x) := rfl

@[simp] theorem Returns.map_incl {A I} (h : f.Returns A I) (x) :
    h.map ((A.cut I).incl x) = f.map x := rfl

theorem Returns.map_mem {A I} (h : f.Returns A I) {s x}
    (hx : x ∈ (A.cut I).word s) (hs : ↑s ⊆ I) :
    h.map x ∈ B.word (s.image f.row) :=
  h (A.cut_le I x.2) hx hs

