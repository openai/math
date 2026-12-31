module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.Suit
public import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Conductive
import OAI.NumberTheory.Langlands.WireSys.OpBasic
import OAI.NumberTheory.Langlands.Spigot.SpigotMap
import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
Dressing automatically gives conduction (and staffing when the
common costumer is available and banks and rank line up).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress

open scoped Ac

open bip in
private theorem reflect_graph {A C D : Ac.{0}} [Abel C] [Abel D]
    (F : AF A C) (G : AF C D) (faithful : G.Faithful) (ex : G.Exact)
    {X Y : A} (p : Sb (F (bip X Y))) (f : Mor (G (F X)) (G (F Y)))
    (e : G.sub p = (F.seq G).graphSb f) : ∃ a, G.map a = f := by
  let l : Mor (bip (F X) (F Y)) (F (bip X Y)) := desc (F.map inl) (F.map inr)
  apply faithful.exists_of_sub_graph f (l.pull p)
  rw [ex.sub_pull,e]
  ext v
  rw [Mor.mem_pull]
  have hv : G.map l v = (F.seq G).pair (G.map fst v) (G.map snd v) :=
    G.map_desc_apply _ _ _
  rw [hv, AF.pair_mem_graphSb, AF.mem_graphSb]

open WireSys

variable {B : Backdrop} {R : Store.{0}} {b : ChartBook R}
  {M : PackOn b B.N.op} [Reamp.{0}]
  {W : WireSys B.N} (d : RankDress W.op M)

variable (r t : R.Region)

theorem special_sub {X} (p : W.op.pred X) :
    d.special.sp p = d.console.w.F.sub (d.m.cut p) :=
  d.base p |>.trans (d.console.base_sub _)

theorem conductive [W.Independent] : (d.tailor r t).Conductive where
  independent := inferInstance
  flat _ _ p := ⟨_, d.direct.base, p, rfl, flat_of_independent p⟩
  graph {X Y} p f h := by
    have e : d.console.w.F.sub (d.m.cut p) =
        (d.m.wire.toAF.seq d.console.w.F).graphSb (f ()) := (d.special_sub p).symm.trans (h ())
    obtain ⟨a,ha⟩ := reflect_graph _ _ d.console.faithful d.console.scales.exact _ _ e
    exact ⟨a, fun _ => ha⟩

omit [Reamp.{0}] in
theorem rank_expand (X) : d.armor.B.rank (d.expand X) = W.op.mass X :=
  (d.console.rank_eq _).trans (d.m.len_eq X)

theorem staffed {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {g : Foundry B S}
    (s : g.Shop)
    (hon : g.costumer.On) (hm : W.op.mass = g.rank)
    (hr : R.Bank r) (ht : R.Bank t) (hd : Disjoint r t) (hb : R.Bank (r ⊔ t)ᶜ) :
    (d.actor r t s).Staffed := by
  have h : ∀ X, d.armor.B.rank (d.expand X) = g.rank X :=
    fun X => (d.rank_expand X).trans (congrFun hm X)
  refine ⟨h,hr,ht,hd,hb,?_⟩
  intro Y
  obtain ⟨X,rfl⟩ := d.expand_bijective.surjective Y
  exact ⟨_, (hon.rotor X).map d.expand.toSTFun h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress
