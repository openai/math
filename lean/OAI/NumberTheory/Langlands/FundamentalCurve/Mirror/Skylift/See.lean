module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift.Fragments
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.HubSpace

/-! Wordwise tests through a skylift. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle Filter Topology
open scoped Ac

set_option autoImplicit false

variable {I : Type} {U : UFrame I}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D]
variable {h : Hub U C D}
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]

namespace Skylift

open Tray

variable {X : I → C} {A : D}
variable (s : Skylift h κ X A)
variable {Λ : Type} (r : ∀ i, κ i → Λ)

variable {σ τ : Type}

/-- Restriction of samples. -/
lemma reframe (l : Λ) {T : ∀ i, Tape σ (X i)} {S : ∀ i, Tape τ (X i)}
    {m : τ → σ}
    (ok : ∀ i, ∀ f ∈ T i, f ∘ m ∈ S i)
    {J : Type} [Fintype J] {e : J → τ} {y}
    (hy : (s.piece r T l).vote (m ∘ e) y) :
    (s.piece r S l).vote e y := by
  rw [vote] at hy ⊢
  obtain ⟨x,hx,eq⟩ := hy
  have h : (aid _).Sends ((s.total T).cut (m ∘ e)) ((s.total S).cut e) :=
    (s.list J).goes_aid.sends fun i x hx => by
      rw [Mor.aid_apply]
      obtain ⟨f,hf,h⟩ := Tray.mem.mp hx
      exact Tray.mem.mpr ⟨_,ok i f hf,h⟩
  exact ⟨x,by simpa using h hx,eq⟩


lemma adapt {T : ∀ i, Tape σ (X i)} {S : ∀ i, Tape τ (X i)} {m : τ → σ}
    {f : ∀ i, τ → Mor (X i) (X i)} {g : τ → Mor A A}
    (h : ∀ t, s.Goes s (fun i => f i t) (g t))
    (ok : ∀ i, (T i).routes (S i) m (f i))
    {x} (hx : (s.total T).good x) :
    (s.total S).good (fun t => g t (x (m t))) := by
  intro J _ e
  have hh := (s.list J).goes_lift s fun j => (s.goes_row j).seq (h (e j))
  obtain ⟨y,hy,eq⟩ := hx (m ∘ e)
  refine ⟨_,hh.sends (u:=samples T (m ∘ e)) (v:=samples S e) (fun i z hz => ?_) hy,?_⟩
  · obtain ⟨w,hw,d⟩ := Tray.mem.mp hz
    refine Tray.mem.mpr ⟨_,ok i _ hw,fun j => ?_⟩
    exact (congrArg _ (d j)).trans ((Mor.seq_apply ..).symm.trans (row_stack (fun j => row (X i) j ≫ₐ f i (e j)) j z).symm)
  · exact fun j => (row_stack ..).trans ((Mor.seq_apply ..).trans (congrArg _ (eq j)))

open ED Space
open scoped Space
variable [Space C] [Space D] (hl : h.Linear)

include hl

lemma goes_scalar (a) :
    s.Goes s (fun _ => scalar _ a) (scalar A a) := by
  refine ⟨_,fun i k x y h => ?_,s.p.map_scalar hl a⟩
  rw [← RelA.pair_mem_sb]
  convert smul_mem a (RelA.pair_mem_sb.mpr h) using 1
  exact bip.el_ext (by simp) (by simp)


lemma rescale (l : Λ) {T : ∀ i, Tape σ (X i)} {S : ∀ i, Tape τ (X i)} (m : τ → σ) (a : τ → K0)
    (ok : ∀ i, ∀ f ∈ T i, (fun t => a t • f (m t)) ∈ S i)
    {x} (hx : (s.piece r T l).good x) :
    (s.piece r S l).good (fun t => a t • x (m t)) := by
  rw [good] at hx ⊢
  simp only [Space.map_smul]
  exact s.adapt (T:=T) (m:=m) (fun t => s.goes_scalar hl (a t)) (fun i => ok i) hx

lemma flat (l : Λ) {T : ∀ i, Tape σ (X i)} {f : σ → K0}
    (ok : ∀ i (x : El (X i)), (fun t => f t • x) ∈ T i) (y : El (s.cell r l).obj) :
    (s.piece r T l).good (fun t => f t • y) := by
  rw [good]
  intro J _ e
  have h := (s.goes_lift s (fun j => s.goes_scalar hl (f (e j)))).sends (u:=fun _ => ⊤)
    (v:=samples T e) (fun i x _ => Tray.mem.mpr ⟨_,ok i x,fun j => (row_stack
      (fun j => scalar (X i) (f (e j))) j x).symm⟩)
  rw [land_top] at h
  exact ⟨_, h (show (s.cell r l).incl y ∈ _ from trivial),fun j =>
    (row_stack ..).trans (Space.map_smul ..).symm⟩


lemma tie (l : Λ) {T : ∀ i, Tape σ (X i)} {u v : σ} {a : K0}
    (ok : ∀ i, ∀ f ∈ T i, f v = a • f u)
    {x} (hx : (s.piece r T l).good x) :
    x v = a • x u := by
  rw [good] at hx
  let e : Bool → σ := fun t => if t then v else u
  obtain ⟨y,hy,d⟩ := hx e
  have h := ((s.goes_row true).add ((s.goes_row false).seq (s.goes_scalar hl (-a)))).sends
    (u:=samples T e) (v:=fun _ => ⊥) (fun i z hz => by
      obtain ⟨f,hf,d⟩ := Tray.mem.mp hz
      simp only [Sb.mem_bot,Mor.add_apply,Mor.seq_apply,scalar_apply]
      change row (X i) true z + -a • row (X i) false z = 0
      rw [← d,← d]
      exact (by rw [show f (e true) = a • f (e false) from ok i f hf,neg_smul,add_neg_cancel]))
    hy
  simp only [land_bot,Sb.mem_bot,Mor.add_apply,Mor.seq_apply,scalar_apply,d,neg_smul] at h
  apply (s.cell r l).incl_monic
  rw [Space.map_smul]
  exact sub_eq_zero.mp ((sub_eq_add_neg ..).trans h)

end Skylift

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
