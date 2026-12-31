module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Basin
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Support
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Probe

/-! Curve-field widening and spreading out in a bank chart. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open AlgebraicGeometry.Langlands
open Set _root_.CategoryTheory AG Space IsLocalRing

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
  {V : CFF.Place k K} {D : CFF.FunctionField k} (a : Dry V D)
  {T : Finset D.Places} (h : a.w ∉ T)
  {X Z : Space k}

private lemma equalize (hx : Charted X)
    (x y : X (D.Reg T)) (e : X.map (a.reg h) x = X.map (a.reg h) y) :
    ∃ T' : Finset D.Places, ∃ i : T ⊆ T',
      a.w ∉ T' ∧ T'.Nonempty ∧ X.map (D.regReg i) x = X.map (D.regReg i) y := by
  obtain ⟨U,hu,r,k⟩ := probe_diag hx.diagonal e
  have hr := r (mem_range_self (closedPoint _))
  obtain ⟨_,⟨f,rfl⟩,hf,sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hr hu
  obtain ⟨S,i,j,ne,u⟩ := a.wider h f (not_not.mp hf)
  refine ⟨S,i,j,ne,k _ (a.reg j) ?_ rfl (a.reg_inj _)⟩
  rintro _ ⟨p,rfl⟩
  apply sub
  exact fun h => p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem h u)

variable [PerfectField K] (p : ℕ) [Fact p.Prime] [CharP k p]
  [PerfectRing K p] [PerfectRing (Bay V) p]

include p in
lemma bridge (hd : Algebra.trdeg k K = 1) (hx : Charted X) (hz : PerfectQP Z)
    (m : Z ⟶ X) (x : X (D.Reg T)) (z : Z (Bay V))
    (e : m.app z = X.map (a.reg h) x) :
    ∃ E, ∃ (b : Dry V E) (S : Finset E.Places), ∃ (hb : b.w ∉ S)
      (g : D.Reg T ⟶ E.Reg S) (f : D.Gen ⟶ E.Gen) (y : Z (E.Reg S)),
    S.Nonempty ∧ g ≫ E.regGen S = D.regGen T ≫ f ∧ g ≫ b.reg hb = a.reg h ∧
    Z.map (b.reg hb) y = z ∧ m.app y = X.map g x := by
  obtain ⟨U,hu,su⟩ := supportedQP p hz z
  obtain ⟨W,hw,sw⟩ := supportedReg p D T (a.reg h)
  obtain ⟨R,hr,sr⟩ := supportedGen p D a.f
  obtain ⟨E,b,hb⟩ := dry V hd _ (((hu.union hw).image Subtype.val).union hr)
  obtain ⟨f,hf⟩ := sr b.f (fun _ h => hb (.inr h))
  obtain ⟨S,q,-,-,r⟩ := b.bigger (T := ∅) (by simp) _ (hu.union hw) (fun x h =>
    hb (.inl ⟨x,h,rfl⟩))
  obtain ⟨g,hg⟩ := sw _ (b.reg_inj q) (fun _ h => r (.inr h))
  obtain ⟨y,hy⟩ := su _ (b.reg_inj q) (fun _ h => r (.inl h))
  obtain ⟨L,i,j,ne,t⟩ := equalize b q hx (m.app y) (X.map g x) (by
    rw [← m.naturality,hy,e,← X.map_comp,hg])
  refine ⟨E,b,L,j,g ≫ E.regReg i,f,Z.map (E.regReg i) y,ne,?_,?_,?_,?_⟩
  · erw [Category.assoc,E.regReg_regGen]
    have c : (g ≫ E.regGen S) ≫ b.f = (D.regGen T ≫ f) ≫ b.f := by
      rw [Category.assoc,← b.reg_sea q,← Category.assoc,hg,a.reg_sea,Category.assoc,hf]
    ext u : 2
    exact b.f.hom.injective (congrArg (fun a : D.Reg T ⟶ _ => a u) c)
  · rw [Category.assoc]; exact hg
  · rw [← Z.map_comp]; exact hy
  · rw [m.naturality,X.map_comp]; exact t

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
