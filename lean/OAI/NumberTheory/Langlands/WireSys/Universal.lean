module

public import OAI.NumberTheory.Langlands.WireSys.Rigid
import OAI.NumberTheory.Langlands.WireSys.Ticket
import OAI.NumberTheory.Langlands.CocycleBalance
import OAI.NumberTheory.Langlands.WireSys.Rel
import OAI.NumberTheory.Langlands.WireSys.Extend
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.TensorPP.Spectate

/-!
# Universality for effective splitting

Rigidity implies effectiveness. Use a common ticket as a relation between
cuts in any two candidate root systems. Rank constancy ensures the relation
is functional; ticket functoriality makes it a partial embedding. For deck
invariants, a ticket specimen, approximating an invariant, has all its
values equally close to the invariant, so the ticket itself approximates
the invariant after cylinder; descend by attainment.
-/

namespace OAI.NumberTheory.Langlands.WireSys
open scoped Ac
open Meter _root_.MeasureTheory

variable {C : Ac} [Tensor C]
  {S T V : WireSys C} [S.Attained] [T.Attained] [T.Independent]
  [V.Attained] [V.Independent]
  {X Y : C} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {p : S.Label (X ⊗ₒ X) G}

namespace Universal

variable (hp : S.Balanced X p) (hr : S.Rigid X p)
  {f : S.Emb T} {u : T.Label X G} (hu : T.Splits X (f.label p) u)
  {i : S.Emb V} {v : V.Label X G} (hv : V.Splits X (i.label p) v)


def relation : T.Rel V where
  rel z w := ∃ x y A, Ticket f u x A ∧ Ticket i v y A ∧ z = x 1 ∧ w = y 1
  top := ⟨_,_,_, .const _ _ ⊤, .const _ _ ⊤, f.app_top.symm, i.app_top.symm⟩
  bot := ⟨_,_,_, .const _ _ ⊥, .const _ _ ⊥, f.app_bot.symm, i.app_bot.symm⟩
  sup := by
    rintro _ _ _ _ _ ⟨_,_,_,hx,hy,rfl,rfl⟩ ⟨_,_,_,hx',hy',rfl,rfl⟩
    exact ⟨_,_,_,hx.sup hx',hy.sup hy',rfl,rfl⟩
  inf := by
    rintro _ _ _ _ _ ⟨_,_,_,hx,hy,rfl,rfl⟩ ⟨_,_,_,hx',hy',rfl,rfl⟩
    exact ⟨_,_,_,hx.inf hx',hy.inf hy',rfl,rfl⟩
  map g := by
    rintro _ _ ⟨_,_,_,hx,hy,rfl,rfl⟩
    exact ⟨_,_,_,hx.map g,hy.map g,rfl,rfl⟩
  pre g := by
    rintro _ _ ⟨_,_,_,hx,hy,rfl,rfl⟩
    exact ⟨_,_,_,hx.pre g,hy.pre g,rfl,rfl⟩
  cyl Z := by
    rintro _ _ _ ⟨_,_,_,hx,hy,rfl,rfl⟩
    exact ⟨_,_,_,hx.cyl Z,hy.cyl Z,rfl,rfl⟩
  rk_eq := by
    rintro _ _ _ ⟨_,_,_,hx,hy,rfl,rfl⟩
    apply mul_left_cancel₀ hp.pos.ne'
    rw [← hx.rk_ticket hr hu, ← hy.rk_ticket hr hv]

local notation "R" => relation hp hr hu hv

theorem base (z : S.pred Y) : (R).rel (f z) (i z) :=
  ⟨_,_,_,.const _ _ z,.const _ _ z,rfl,rfl⟩

theorem event (D : Set G) : (R).rel (u.cell D) (v.cell D) := by
  by_cases h : MeasurableSet D
  · exact ⟨_,_,_,.event hu ((hp.emb f).law_splits hu) h,
      .event hv ((hp.emb i).law_splits hv) h, by simp, by simp⟩
  · rw [cell_not_meas _ h, cell_not_meas _ h]
    exact (R).bot

variable (hg : (f.range ⊔ T.spanLabel u).attain = ⊤)
include hg

theorem dom : (R).dom.attain = ⊤ := by
  apply top_unique
  rw [← hg]
  exact Sub.attain_mono (sup_le
    (Emb.range_le_iff.mpr (fun z ↦ ⟨_, base hp hr hu hv z⟩))
    (spanLabel_le.mpr (fun D ↦ ⟨_, event hp hr hu hv D⟩)))


theorem extend :
    ∃ g : T.Emb V, g.comp f = i ∧ g.label u = v ∧
      ∀ {Y} {z : T.pred Y} {w}, (R).rel z w → g z = w := by
  obtain ⟨h, hh⟩ := (R).exists_emb
  obtain ⟨g, hg', -⟩ := Emb.extend_attain (e := (R).dom.incl)
    (by rw [Emb.range_incl]; exact dom hp hr hu hv hg) h
  have he {Y} {z : T.pred Y} {w} (hz : (R).rel z w) : g z = w := by
    let z' : (R).dom.sys.pred Y := ⟨z, _, hz⟩
    change (g.comp (R).dom.incl) z' = _
    rw [show g.comp (R).dom.incl = h from hg']
    exact (R).functional (hh z') hz
  exact ⟨g, Emb.ext (fun z ↦ he (base hp hr hu hv z)),
    Meter.ext (fun D _ ↦ he (event hp hr hu hv D)), he⟩


include hp hr hu

theorem move {x : G → T.pred Y} {A} (hx : Ticket f u x A) (b : G) :
    ∃ d : T.Emb T, d.comp f = f ∧ d (x 1) = x b := by
  obtain ⟨d, hd, -, he⟩ := extend hp hr hu (hu.shift b⁻¹) hg
  exact ⟨d, hd, he ⟨_,_,_,hx,hx.shift b,rfl,by simp⟩⟩

theorem invariant_dist {x : G → T.pred Y} {A} (hx : Ticket f u x A)
    {w : T.pred Y} (hw : ∀ d : T.Emb T, d.comp f = f → d w = w) :
    dist (T.ten.lcyl X w) (f (A 1)) = T.mass X * dist w (x 1) := by
  have hd : (fun g ↦ rdist w (x g)) = fun _ ↦ dist w (x 1) := by
    funext g
    obtain ⟨d, hd, he⟩ := move hp hr hu hg hx g
    rw [← dist_eq_rdist, ← d.dist_app w (x 1), hw _ hd, he]
  have ht : u.IsTag (T.pair X Y) (fun _ ↦ w) (T.ten.lcyl X w) := u.isTag_const ..
  rw [dist_eq_rdist, ht.rdist_eq hx.tag, hd, integral_const, smul_eq_mul,
    measureReal_apply _ .univ, cell_univ, rk_top,
    show rk (⊥ : T.pred X) = 0 from T.len.bot, sub_zero]


theorem invariant {w : T.pred Y} (hw : ∀ d : T.Emb T, d.comp f = f → d w = w) :
    f.range.mem w := by
  have hX : 0 < T.mass X := by rw [← f.mass_eq]; exact hp.pos
  suffices f.range.mem (T.ten.lcyl X w) from
    f.attainClosed_range (Sub.approx_of_cyl hX
      (by rw [← T.ten.braid_lcyl]; exact f.range.map _ this))
  have hap : (relation hp hr hu hu).dom.Approx w :=
    Sub.mem_attain_iff.mp (by rw [dom hp hr hu hu hg]; trivial)
  apply f.attainClosed_range
  intro ε hε
  obtain ⟨Z, _, hZ, ⟨_, x, _, A, hx, -, rfl, -⟩, hd⟩ := hap _ (div_pos hε hX)
  refine ⟨Z, _, hZ, f.range.map (tAssoc X Y Z).inv (f.app_mem_range (A 1)), ?_⟩
  rw [← T.dist_map_hom (tAssoc X Y Z), T.map_hom_inv]
  change dist (T.ten.cyl12 Z _) _ < _
  rw [← T.ten.lcyl_cyl_eq, invariant_dist hp hr hu hg hx
    (fun d he ↦ by rw [d.app_cyl, hw d he]), mul_comm]
  rwa [div_mul_eq_mul_div, lt_div_iff₀ hX] at hd

end Universal

public theorem Balanced.effective (hp : S.Balanced X p) (hr : S.Rigid X p) :
    S.Effective X p where
  toBalanced := hp
  extension := by
    intro _ _ _ _ _ hu hg _ _ _ _ _ hv
    obtain ⟨g,h,h',-⟩ := Universal.extend hp hr hu hv hg
    exact ⟨g,h,h'⟩
  invariants _ _ hu hg _ _ := Universal.invariant hp hr hu hg

end OAI.NumberTheory.Langlands.WireSys
