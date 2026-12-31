module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster.OnAir
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Pixel
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.MatchCarry
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchOn
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Roster

/-! # Price formula via Aster Ledger -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster

open AG Space Mint Stars Ordnance Filter _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {i : R.I} {X Y : A.Rig} {s : Seat (rig X)}

variable {σ : Type} [Finite σ] {d : Dial S σ} {j : ℕ}


namespace Broadcast

section Transport
open Counter Battalion

variable (b : A.Body) (hd : d.Valid) {t : Seat (rig Y)}
    (u : X.Arrow Y) (h : Holds u s t)

lemma news {x : s.node.K} {p : (deskAt d X).desk.Script}
    (m : (A.chamber d).Newser (z := pixel s) j x p) :
    (A.chamber d).Newser (z := pixel t) j ((wire u h).kPull x)
      ((relay b hd u).script p) := by
  have := roster_rich b hd
  let f := u.parade d
  intro _ _ e
  obtain ⟨w,P,a,rfl,rfl⟩ := (Desk.Hom.mem_script f.hom).mp e
  change t.node.MatchOn _ _ (((A.roster d).q Y).extent (f.depth w)) _ _
  rw [f.extent_depth]
  exact ((m a).pull (wire u h)).remap f.vec _ f.H (hom_exp f.hom _)

public lemma balance {ι : Type*} [Fintype ι] {x : ι → s.node.K} {r c p}
    (m : s.node.BalanceOn (deskAt d X).H j ((deskAt d X).whereAll r) x c p)
    {κ : Type*} [Fintype κ] {y : κ → t.node.K} {e : κ → ℂ}
    (eq : ∀ a : t.node.K →ₗ[ℚ] ℂ, ∑ k, e k * a (y k) = ∑ n, c n * a ((wire u h).kPull (x n))) :
    t.node.BalanceOn (deskAt d Y).H j ((deskAt d Y).whereAll (r.map (relay b hd u).depth))
      y e ((relay b hd u).poly p) := by
  have := roster_rich b hd
  let f := u.parade d
  intro Z v red ok a g k
  have ok' : ∀ z, ptMap v.f z ∈ ptMap (wire u h).f ⁻¹' ((deskAt d X).whereAll r) := by
    intro z w mw
    change ptMap v.f z ∈ f.region (((A.roster d).q X).extent w)
    rw [← f.extent_depth]
    exact ok z _ (List.mem_map.mpr ⟨_,mw,rfl⟩)
  specialize eq (a.comp v.kPull)
  simp only [LinearMap.comp_apply] at eq
  rw [eq]
  refine m.pull (wire u h) v red ok' a (g.comp f.poly.toLinearMap) (fun _ _ r => k ?_)
  refine r.remap f.vec _ (fun z => ?_) (hom_exp f.hom _)
  exact congrArg (EPicR.pull v.map) (f.H z)


lemma path (a : A.Armed) {Z : A.Rig} (v : Y.Arrow Z) (r : X.Arrow Z) :
    (relay b hd v).comp (relay b hd u) = relay b hd r := by
  have := roster_rich b hd
  have eq : (v.parade d).comp (u.parade d) = r.parade d :=
    Move.ext (a.policy.uniq ((v.parade d).comp (u.parade d)).mem r.move)
  change (v.parade d).hom.comp (u.parade d).hom = (r.parade d).hom
  rw [← Move.comp_hom, eq]

end Transport

variable [ReelBase R] [ScanAPI R] [MarkerAPI R.p R.k R.n R.E]

public lemma venue (b : A.Body) (l : Finset (Ask A)) (i : R.I) :
    ∀ᶠ Z : A.Rig in atTop, ∃ t : Seat (rig Z), t.cap ⊆ Z.heath i ∧ Serves Z t i l := by
  filter_upwards [serves b l i]
  rintro Z ⟨t,g,u,-,e⟩
  exact ⟨t,e ▸ Set.iUnion_subset fun k => Z.cap_heath i (u k),g⟩

private lemma link (a : A.Armed) (b : A.Body) {P : Labeled A → Prop}
    (f : ∀ᶠ l in season A i, P l) (hs : s.cap ⊆ X.heath i)
    {κ : Type*} [Finite κ] {Y : κ → A.Rig} {t : ∀ k, Seat (rig (Y k))}
    (ht : ∀ k, (t k).cap ⊆ (Y k).heath i) :
    ∃ (Z : A.Rig) (z : Seat (rig Z)) (u : X.Arrow Z) (v : ∀ k, (Y k).Arrow Z),
      Holds u s z ∧ (∀ k, Holds (v k) (t k) z) ∧ z.cap ⊆ Z.heath i ∧
      ∀ m, P ⟨Z,z,m⟩ := by
  have : Nonempty A.Rig := ⟨X⟩
  have : IsDirectedOrder A.Rig := ⟨a.upper⟩
  obtain ⟨l,p⟩ := f
  have y : ∀ᶠ Z in atTop, ∀ k, Y k ≤ Z :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨Z,g,⟨u⟩,vy,w,hw,lw⟩ :=
    (p.and ((eventually_ge_atTop X).and (y.and (venue b l i)))).exists
  let v k := (show Nonempty ((Y k).Arrow Z) from vy k).some
  let s' := (pixel s).pull u.transplant.map
  let t' k := (pixel (t k)).pull (v k).transplant.map
  let z : Seat (rig Z) :=
    ⟨w.cap ∪ (s'.set ∪ ⋃ k, (t' k).set),
     w.closed.union (s'.closed.union (isClosed_iUnion_of_finite fun k => (t' k).closed)),
     w.stable.union (s'.stable.union (.iUnion fun k => (t' k).stable))⟩
  refine ⟨Z,z,u,v,fun _ h => Or.inr (Or.inl h),
    fun k _ h => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨k,h⟩)), ?_, ?_⟩
  · exact Set.union_subset hw (Set.union_subset
      ((Set.preimage_mono hs).trans (u.heath _))
      (Set.iUnion_subset fun k => (Set.preimage_mono (ht k)).trans ((v k).heath _)))
  · intro m
    apply g
    intro q qm
    obtain ⟨r,sel,sub⟩ := lw q qm
    exact ⟨r,sel,sub.trans Set.subset_union_left⟩

public theorem accord (a : A.Armed) (b : A.Body) {w : Speech X s}
    {κ : Type*} [Fintype κ] {Y : κ → A.Rig} {t : ∀ k, Seat (rig (Y k))}
    {y : ∀ k, Speech (Y k) (t k)} {g : κ → Ledger A i} {c : κ → ℂ}
    (hs : s.cap ⊆ X.heath i)
    (ht : ∀ k, (t k).cap ⊆ (Y k).heath i)
    (f : Air X s w (∑ k, c k • g k))
    (p : ∀ k, Air (Y k) (t k) (y k) (g k)) :
    ∃ (Z : A.Rig) (z : Seat (rig Z)) (u : X.Arrow Z) (v : ∀ k, (Y k).Arrow Z)
      (l : Holds u s z) (n : ∀ k, Holds (v k) (t k) z),
      z.cap ⊆ Z.heath i ∧
      ∀ m : z.node.K →ₗ[ℚ] ℂ,
        ∑ k, c k * y k (m.comp (wire _ (n k)).kPull) = w (m.comp (wire u l).kPull) := by
  obtain ⟨e,eg,ee⟩ := f
  choose r rg rr using p
  have eq : ((∑ k, c k • r k) : Labeled A → ℂ) =ᶠ[season A i] e := by
    apply Germ.coe_eq.mp
    rw [← eg]
    exact (map_sum (Germ.coeAddHom (season A i)) (fun k => c k • r k) _).trans
      (Finset.sum_congr rfl fun k _ => by rw [rg]; rfl)
  obtain ⟨Z,z,u,v,l,n,h,d⟩ := link a b (ee.and ((eventually_all.mpr rr).and eq)) hs ht
  refine ⟨Z,z,u,v,l,n,h,?_⟩
  intro m
  obtain ⟨o,pp,rel⟩ := d m
  rw [o u l,Finset.sum_apply] at rel
  exact Eq.trans (Finset.sum_congr rfl fun k _ =>
    congrArg (c k * ·) (pp k (v k) (n k)).symm) rel


universe u v

public theorem onAir (a : A.Armed) (b : A.Body) (sc : Scepter.{u} A b) : OnAir.{u,v} A b := by
  intro σ _ d hd X κ _ i j Y q g c r p rep hr bal
  obtain ⟨s,ι,_,x,d',hs,air,bal⟩ := bal
  choose t y ht hy news0 using rep
  obtain ⟨Z,z,u,v,l,n,hz,eq⟩ := accord a b hs ht air hy
  have f := sc (chamber_valid b hd) (X := Z) True.intro i j (z := pixel z)
    hz (fun k => news b hd (v k) (n k) (news0 k)) (by simpa) (balance b hd u l bal eq)
  filter_upwards [f,eventually_ge_atTop Z]
  rintro W pay ⟨j⟩ u' v'
  simp_rw [← path b hd u a j u', fun k => (path b hd (v k) a j (v' k)).symm,
    Desk.Hom.script_comp, Desk.Hom.poly_comp]
  specialize pay j
  simp only [List.map_map] at pay
  exact pay

end Broadcast

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster
