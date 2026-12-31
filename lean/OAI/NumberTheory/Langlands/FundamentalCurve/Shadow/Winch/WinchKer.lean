module

import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import Mathlib.SetTheory.Cardinal.Continuum
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.BaseBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch.WinchLift
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
import OAI.NumberTheory.Langlands.WatchBasic
import OAI.NumberTheory.Langlands.SbFactor

/-! # Strict kernel after amplification -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch

open CategoryTheory.Langlands
open ArithmeticIntersections Arith
open scoped Ac

section

variable {C : Ac} [Abel C] {X Y Z : C}

private theorem fork (f : Mor X X) (u v : Mor X X)
    (k : Mor Y X) (p : Mor X Y) (i : Mor Z X) (j : Mor X Z)
    (ker : k.range = f.ker) (ran : i.range = f.range)
    (uk : u = p ≫ₐ k) (kp : k ≫ₐ p = aid _) (ij : i ≫ₐ j = aid _)
    (t : u + v = aid _) :
    u ≫ₐ f = 0 ∧ ∃ g, f ≫ₐ g = v := by
  subst u
  constructor
  · rw [Mor.seq_assoc,Mor.range_le_ker_iff.mp ker.le,Mor.seq_zero]
  have kv : k ≫ₐ v = 0 := by
    rw [eq_sub_iff_add_eq.mpr (Eq.trans (add_comm _ _) t)]
    rw [Mor.seq_sub,Mor.seq_aid, ← Mor.seq_assoc,kp,Mor.aid_seq,sub_self]
  have h : f.ker ≤ v.ker := ker ▸ Mor.range_le_ker_iff.mpr kv
  have q : (f ≫ₐ j) ≫ₐ i = f := by
    conv => rhs; rw [← Mor.seq_aid f]
    rw [Mor.seq_assoc, ← sub_eq_zero, ← Mor.seq_sub, ← Mor.range_le_ker_iff,
      ← ran, Mor.range_le_ker_iff, Mor.seq_sub, ← Mor.seq_assoc, ij,
      Mor.aid_seq,Mor.seq_aid,sub_self]
  have e : (f ≫ₐ j).Epic := by
    rw [Mor.epic_iff_range,Mor.range_seq,← ran,← Mor.range_seq,ij,Mor.range_aid]
  have s : (f ≫ₐ j).ker ≤ v.ker := by
    apply le_trans _ h
    simpa only [q] using Mor.ker_le_seq (f ≫ₐ j) i
  exact ⟨j ≫ₐ e.desc v s, by rw [← Mor.seq_assoc,e.seq_desc]⟩

end

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable (L : T.Level) {X : B.R.NG}

private theorem two (comp : L.Compress) (H : Hoist (rail L) (len _))
    (U V : (B.R.ofNG X).Cut) (hU : L.WireCut U) (hV : L.WireCut V) :
    ∃ S Y Z Y' Z', (B.R.ofNG S).rank = 1 ∧
      L.CanSplit U Y Z S ∧ L.CanSplit V Y' Z' S := by
  let p (i : Bool) := if i then V else U
  have hp : ∀ i, L.WireCut (p i) := by rintro (_|_); exact hU; exact hV
  have size (D : B.R.G) :
      ∃ Y : B.R.NG, B.R.rank D = (B.R.ofNG Y).rank :=
    let ⟨Y,m⟩ := H.strong.all_sizes _ (B.R.rank_nonneg D)
    ⟨Y,m.symm⟩
  choose Y y using fun i => size (p i).obj
  choose Z z using fun i => size (p i).quot
  obtain ⟨S,s,v⟩ := comp.split (fun _ => X) Y Z p hp y
    (fun i => by rw [← y,← z]; exact B.R.rank_exact (p i).short)
  exact ⟨S,_,_,_,_,s,v false,v true⟩


private theorem cuts (u : Mor X X) (hu : L.WireRat u) [ResolutionAPI false] :
    L.WireCut (X := X) (B.R.ng.map u).ker ∧ L.WireCut (X := X) (B.R.ng.map u).range := by
  obtain ⟨f,k,rfl⟩ := hu
  rw [← L.liftCut_ker,← L.liftCut_range]
  exact ⟨cut_ok L _ k.ker,cut_ok L _ (k.fiber_im ▸ Bundle.rational_fiber ..)⟩

private theorem expand (f : Mor X X) (S : B.R.NG) :
    (B.R.ng.map (f ▷ₐ S)).ker = (B.R.ng.map f).ker.tensor ⊤ ∧
    (B.R.ng.map (f ▷ₐ S)).range = (B.R.ng.map f).range.tensor ⊤ := by
  rw [Sb.tensor_top,Sb.tensor_top,(tRight_exact _).sub_ker,(tRight_exact _).sub_range]
  exact ⟨rfl,rfl⟩

theorem kerSplit [SecondCountableTopology T.K] [L.CoreScores] [ResolutionAPI false]
    (comp : L.Compress) (H : Hoist (rail L) (len _)) :
    L.wires.KerSplit := by
  intro X f hf
  obtain ⟨k,m⟩ := cuts L f hf
  obtain ⟨S,Y,Z,V,T',s,⟨a,b,d⟩,⟨j,_,e⟩⟩ := two L comp H _ _ k m
  have pos : 0 < L.wires.size S := by
    change 0 < B.R.rkNG (aid S)
    change B.R.rank (B.R.ng S) = _ at s
    rw [B.R.rkNG_aid,s]
    exact one_pos
  obtain ⟨fk,fr⟩ := expand f S
  obtain ⟨v,g,t⟩ := fork (B.R.ng.map (f ▷ₐ S)) (B.R.ng.map a.e) (B.R.ng.map b.e)
    (B.R.ng.map a.i) (B.R.ng.map a.p) (B.R.ng.map j.i) (B.R.ng.map j.p)
    (d.range_eq.trans fk.symm) (e.range_eq.trans fr.symm) rfl a.ip j.ip d.total
  exact ⟨S, ⟨_,_,a,b,d.total⟩, pos, ⟨v,g,t⟩,
    ⟨(L.wireStrict_iff _).mp d.valid.i,(L.wireStrict_iff _).mp d.valid.p⟩,
    ⟨(L.wireStrict_iff _).mp d.valid'.i,(L.wireStrict_iff _).mp d.valid'.p⟩⟩

open Cardinal

theorem common [SecondCountableTopology T.K] [L.CoreScores] [L.Supply] :
    Common (len B.R.N) := by
  intro ι _ U h
  have m (X : B.R.N) : L.wires.size X = len _ X := B.R.rkNG_aid _
  obtain ⟨W,s,v⟩ := L.pack U
    (mk_le_aleph0.trans aleph0_le_continuum)
    (fun i => by rw [m,h]; exact one_pos)
  refine ⟨W,(m W).symm.trans s,fun i => ?_⟩
  obtain ⟨V,-,e,k⟩ := v i
  obtain ⟨a,x⟩ := (L.clear_iff_integral _).mp k
  obtain ⟨b,y⟩ := (L.clear_iff_integral _).mp (L.wires.clear_inv k)
  refine ⟨V,⟨a,b,B.R.faithful_nWeak ?_,B.R.faithful_nWeak ?_⟩⟩
  all_goals
    change B.R.nWeak.map a = e.hom at x
    change B.R.nWeak.map b = e.inv at y
    erw [AF.map_seq,x,y,AF.map_aid]
  · exact e.hom_inv
  · exact e.inv_hom

open Transverse

theorem haveCompression [HaveLevelScores] [HaveSupply]
    [ResolutionAPI false] [BaseStrongAPI] [BaseStrongOpAPI] : HaveCompression where
  compress L := compress L (hoist L) (common L)
  kerSplit L := kerSplit L (compress L (hoist L) (common L)) (hoist L)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch
