module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Vital
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Watcher.Voyage
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Lookout

/-!
# The treasurer allows pole business at a layout
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Filter Set Sampling Wall AG

universe u v
open _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {B : Type} [Fintype B] [DecidableEq B]
  {I : Type u} {U : UFrame I}
  {Q : Shape (l.roster B)} {C : Scene Q l.field}

variable {O : Layer Q} {M : Farm O}
  {A : Type v} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul


variable {r : Station I l y} {a : Badges} {v : Viewport U}
  {P : Surface (U.Sky (r.poses a)) A}
  {Z : Finset ℕ} {N : Layout l y Z} {D J : Type}

lemma Layout.Active.wing {cost : ℕ → ℝ} {v : I → Venue l y} (act : N.Active cost U v) :
    1 ∈ Crystal.wing N.cone :=
  ⟨act.one,fun _ => zero_lt_one⟩

variable (w : Watcher r.v Q) (hv : w.view.Views Z)

lemma Watcher.good (act : N.Active r.v0.tariff U r.v)
    (b : Bill C.Strings D (Poster l B)) :
    (w.stand hv N b).Good U r.v0.tariff :=
  let ⟨_,h⟩ := (Watcher.holds_often b.x).exists
  act.good _ _ _ _ (.of_forall fun _ => w.launch_holds _ _ h)

lemma Watcher.staffed (act : N.Active r.v0.tariff U r.v)
    (va : r.Valid U a) (ha : a.slots = Z)
    (b : Bill C.Strings D (Poster l B)) :
    (w.stand hv N b).Staffed r a U :=
  act.staffed _ _ _ _ va ha

lemma Treasurer.paid (tre : Treasurer r a v P) (ha : a.slots = Z)
    (act : N.Active r.v0.tariff U r.v)
    (b : Bill C.Strings D (Poster l B)) :
    (w.stand hv N b).Upper r a v P :=
  tre.upper _ (w.good hv act b) (w.staffed hv act tre.valid ha b)

variable [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
  {G : Plaques J D}


variable {w hv} in
lemma Treasurer.bankable (tre : Treasurer r a v P) {ha : a.slots = Z}
    (act : N.Active r.v0.tariff U r.v) (hc : w.view.Sees r.v0 C)
    {L : Landing l B D} {s : Sounding} {p : Port G C.Strings (Poster l B)} :
    (w.wharf r a hv ha C L s N v P).Bankable p Poster.area Q.dim (factor r a Z) := by
  rw [← card_pegboard hv hc]
  exact billWharf_bankable _ _ tre.fund (fun _ _ => tre.paid _ _ ha act _)
    (fun _ _ => act.wing) (fun _ => N.area_stand ..)

section

omit [DecidableEq B]
variable {X : Type} [SMul J X]
  {L : Landing l B D} {T : Booth G X}
  {V : ℝ → Prop} {wt : PlaqueRoot G → ℝ} {m : ℕ} {ω : ℝ}
  (tame : L.Tame wt) (one : ∀ x : X, (1 : J) • x = x)
  (sell : T.Sellable V wt m ω)

include tame one sell

lemma Landing.Tame.sells : (L.port T V).Sells Poster.area m ω :=
  Port.sells_of_canvas one sell (canvas := fun c =>
    tame.canvas T c (fun _ _ _ => univ) (fun _ _ _ => Filter.univ_mem)
      (fun _ => ∅) (by simp)) (hon := fun _ => And.left)


lemma Landing.Tame.looped {tests : X → Finset (Set D)}
    (ht : ∀ x, ∀ s ∈ tests x, s ∈ G.large) :
    (L.port T V).Looped Poster.area (fun b => L.Pure (tests b.x) b.toPacket) m :=
  ⟨_,_,_,one,sell,fun _ => And.left,
   fun c => tame.canvas T c (fun _ _ _ => univ) (fun _ _ _ => Filter.univ_mem) tests ht⟩
end

variable {patch : Plaques (l.roster B).JAll (l.setting B).D}

abbrev pier (T : Booth patch C.Strings) :=
  (ordinary l B).port T (VG l.field.K)

lemma ordinaryTame [HaveLandings] :
    (ordinary l B).Tame (priceWeight (l := l) (B := B)) :=
  HaveLandings.ordinary_tame l B

lemma Sale.sells_of_tame {T : Booth patch C.Strings} {ω : ℝ}
    (sale : Sale T ω) (tame : (ordinary l B).Tame (priceIndex (patch := patch))) :
    (pier T).Sells Poster.area Q.dim ω :=
  tame.sells (one_smul _) sale.openForSale.sellable

lemma Sale.sells [HaveLandings] {T : Booth (l.setting B).plaques C.Strings} {ω : ℝ}
    (sale : Sale T ω) :
    (pier T).Sells Poster.area Q.dim ω :=
  sale.sells_of_tame ordinaryTame

lemma activeLayout [HaveLayout] (va : r.Valid U a) :
    ∃ N : Layout l y a.slots, N.Active r.v0.tariff U r.v :=
  let ⟨_,atLim⟩ := HaveLayout.make _ r.v0.tariff _ va.legal
  ⟨_,atLim.active va.v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
