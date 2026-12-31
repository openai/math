module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Round
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Spine

/-!
# Transporting ink arrows on a spine
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander
open Mirror
open scoped Ac

variable {L : Ac.{0}} [Tensor L] {I : Type} {U : UFrame I}
  {A : I → Gear} {z : ∀ i, TFun L (A i).N}
  {B : Bench} {s : Socket B} {D : Depot s.palet} {θ : TFun L B.N}
  {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]

/-- A spine sends its entire signal into a common porthole. -/
structure Round.Signal (r : Round D θ U A z) (G : Palet N C) (F : TFun L N) where
  full : G.ev.Full
  faithful : G.ev.Faithful
  link : (G.port.pull F).Emb r.p
  hits {X} (a : s.palet.Cut (θ X)) : D.sal a →
    ∃ b, link.sb b = r.picked.sb (r.e.take a)

section
variable {T : Ac.{0}} [Abel T] [Measured T] {F : AF L C} {M : AF L T}
  {p : Porthole F} {q : Porthole M} (e : p.Emb q) {X Y : L}

lemma seen {a b : Sb (F X)} (h : e.sb a = e.sb b) : a = b := e.injective h
lemma seenMap {f g : Mor (F X) (F Y)} (h : e.map f = e.map g) : f = g :=
  F.graphSb_inj.mp (seen e (by rw [e.graph,e.graph,h]))

lemma slot (f : Mor X Y) (a : Sb (F X)) :
    e.sb ((F.map f).push a) = (M.map f).push (e.sb a) := by
  rw [e.push,e.map_map]

lemma seen_top : e.sb (X := X) ⊤ = ⊤ := e.app_top
lemma seen_bot : e.sb (X := X) ⊥ = ⊥ := e.app_bot

lemma reflectGraph (b : Mor (M X) (M Y)) (a) (h : e.sb a = M.graphSb b) :
    ∃ f, e.map f = b := by
  let v : Sb (F (bip X Y)) := F.prodSb ⊥ ⊤
  have t : e.sb v = M.prodSb ⊥ ⊤ := by
    unfold v
    rw [← F.pull_fst,e.pull,e.map_map,seen_bot,M.pull_fst]
  obtain ⟨f,rfl⟩ := F.of_complement a
    (seen e (show _ from (show e.sb (a ⊓ v) = e.sb a ⊓ e.sb v from
      e.app_inf _ _).trans (by rw [h,t,M.graphSb_inf,seen_bot])))
    (seen e ((show e.sb (a ⊔ v) = e.sb a ⊔ e.sb v from
      e.app_sup _ _).trans (by rw [h,t,M.graphSb_sup,seen_top])))
  exact ⟨f,M.graphSb_inj.mp ((e.graph _).symm.trans h)⟩

end

private lemma wplay {F : AF N C} (p : Porthole F) (i : TFun L N)
    {X Y : L} (f : Mor (i X) (i Y)) (Z) :
    (p.pull i).active.wr (F.map f) Z = F.map (wmove i f Z) := by
  apply (F.iso (i.mul X Z)).hom_isIso.cancel_left.mp
  dsimp only [AF.iso]
  rw [← p.pull_wr,p.active.wr_passive,← F.map_seq,← F.map_seq,wmove,
    IsoA.hom_inv_seq]


lemma Round.graphed (r : Round D θ U A z) {X Y : L} (f : Mor (θ X) (θ Y)) :
    ∃ a, D.sal a ∧ r.e.take a = (θ.toAF.seq r.e.ev).graphSb (r.e.ev.map f) := by
  let d := (θ.map bip.fst ≫ₐ f) - θ.map bip.snd
  refine ⟨_, D.comap d (D.bot _), ?_⟩
  have g : (r.e.ev.map d).pull ⊥ = (θ.toAF.seq r.e.ev).graphSb (r.e.ev.map f) := by
    simp only [d,AF.map_sub,AF.map_seq]
    ext
    rw [AF.mem_graphSb, Mor.mem_pull, Sb.mem_bot,Mor.sub_apply,Mor.seq_apply,sub_eq_zero]
    rfl
  rw [← g, ← r.e.take_sb ((r.e.ev.map d).pull ⊥),
    r.e.showCut.pull,r.e.showCut.map_map,seen_bot]
  rfl

namespace Round.Signal

variable {r : Round D θ U A z} {G : Palet N C} {F : TFun L N}
  (c : r.Signal G F) {X Y : L}

def Fits (f : Mor (θ X) (θ Y)) (g : Mor (F X) (F Y)) : Prop :=
  r.picked.watch.Rel (r.e.ev.map f) (c.link.map (G.ev.map g))

lemma fits_unique {f : Mor (θ X) (θ Y)} {g k} (u : c.Fits f g) (v : c.Fits f k) : g = k :=
  c.faithful (seenMap c.link (Obs.Rel.unique u v))

lemma lift (f : Mor (θ X) (θ Y)) (h : D.ink.allows f) :
    ∃ g, c.Fits f g := by
  obtain ⟨u,v,_⟩ := r.arrow f h
  obtain ⟨a,t,e⟩ := r.graphed f
  obtain ⟨b,j⟩ := c.hits a t
  rw [e] at j
  obtain ⟨x,rfl⟩ := reflectGraph c.link u b (j.trans v)
  obtain ⟨y,rfl⟩ := c.full x
  exact ⟨y,v⟩

lemma fits_base (a : Mor X Y) :
    c.Fits (θ.map a) (F.map a) := by
  have e : c.link.map (G.ev.map (F.map a)) = _ := c.link.map_map a
  rw [Fits,e]
  exact r.picked.watch.rel_map a

lemma fits_move {f : Mor (θ X) (θ Y)} {g} (h : c.Fits f g) (Z) :
    c.Fits (wmove θ f Z) (wmove F g Z) := by
  rw [Fits, ← wplay r.e.port, ← wplay G.port,c.link.map_wr]
  apply Obs.Rel.wr h
  exact Obs.wr_of_cyl _ _ _ fun Y p => r.picked.cyl p Y

set_option backward.isDefEq.respectTransparency.types false in
lemma cable : ∃ s : CableMap r.script.write F,
    ∀ {X Y} (f : Mor (r.script.write X) (r.script.write Y)),
      c.Fits (D.ink.incl.map f) (s.mv f) := by
  choose k e using fun {X Y} (f : Mor (r.script.write X) (r.script.write Y)) =>
    c.lift (X := X) (Y := Y) f.val f.property
  refine ⟨⟨@k, ?_, ?_, ?_, ?_⟩, @e⟩
  · intro X Y a
    exact c.fits_unique (e _) (c.fits_base a)
  · intro X Y Z f g
    apply c.fits_unique (e _)
    change c.Fits (f.val ≫ₐ g.val) _
    rw [Fits,AF.map_seq,AF.map_seq,c.link.map_seq]
    exact Obs.Rel.seq (e _) (e _)
  · intro X Y f g
    apply c.fits_unique (e _)
    change c.Fits (f.val + g.val) _
    have add := show c.link.map (_ + _) = _ from
      c.link.hom.mapWire_add (G.ev.map (k f)) (G.ev.map (k g))
    erw [Fits,AF.map_add,AF.map_add,add]
    exact Obs.Rel.add (e _) (e _)
  · intro X Y f Z
    exact c.fits_unique (e _) (c.fits_move (e _) Z)

def Posted (x : s.palet.Cut (θ X)) (b : G.Cut (F X)) : Prop :=
  D.sal x ∧ c.link.sb b = r.picked.sb (r.e.take x)

lemma posted {x : s.palet.Cut (θ X)} (h : D.sal x) : ∃ b, c.Posted x b := by
  obtain ⟨b,k⟩ := c.hits x h
  exact ⟨b,h,k⟩

variable {c}
variable {x : s.palet.Cut (θ X)} {x' : s.palet.Cut (θ Y)}
  {b : G.Cut (F X)} {b' : G.Cut (F Y)}

lemma Posted.unique {b₁} (h : c.Posted x b) (k : c.Posted x b₁) : b = b₁ :=
  seen c.link (h.2.trans k.2.symm)

lemma Posted.size (h : c.Posted x b) :
    G.size b / G.W = s.palet.size x / s.palet.W := by
  have l : (len r.T).sb (c.link.sb b) / _ = _ := c.link.asSpec.size b
  rw [h.2,r.picked.size] at l
  have t : (len s.H.C).sb (r.e.showCut.sb (r.e.take x)) / _ = _ :=
    r.e.showCut.asSpec.size (r.e.take x)
  rw [r.e.sb_take (r.exhibits h.1)] at t
  rw [s.fit.w] at t
  exact l.symm.trans t.symm

lemma top (c : r.Signal G F) : c.Posted (X:=X) ⊤ ⊤ := by
  refine ⟨D.top _,?_⟩
  rw [seen_top, ← seen_top r.e.showCut,r.e.take_sb]
  exact r.picked.sp_top.symm

lemma Posted.leads (h : c.Posted x b) (k : c.Posted x' b')
    {f g} (u : c.Fits f g) (l : s.palet.Leads x f x') :
    G.Leads b g b' := by
  change (G.ev.map _).push _ ≤ _
  rw [← c.link.sb_le_sb,c.link.push,h.2,k.2]
  apply Obs.Rel.inc u
  erw [← r.e.showCut.sb_le_sb, slot,r.e.sb_take (r.exhibits h.1),r.e.sb_take (r.exhibits k.1)]
  exact l

lemma post_paid (f : Mor (θ X) (θ Y)) (h : D.ink.allows f)
    {g} (u : c.Fits f g) (p : D.paid (D.ink.arrow h)) :
    c.Posted (s.palet.map f ⊤) (G.map g ⊤) := by
  obtain ⟨t,v,d⟩ := r.arrow f h
  refine ⟨D.map _ (D.top _),?_⟩
  change c.link.sb ((G.ev.map g).push ⊤) = _
  have q := slot r.e.showCut f ⊤
  rw [seen_top] at q
  have q' : r.e.take (s.palet.map f ⊤) = _ := q ▸ r.e.take_sb _
  rw [c.link.push, seen_top, Obs.Rel.unique u v,d p,q']

lemma Posted.wrap (h : c.Posted x b) (Y) :
    c.Posted
      (s.palet.map (θ.mul X Y).hom (s.palet.wr x (θ Y)))
      (G.map (F.mul X Y).hom (G.wr b (F Y))) := by
  let v := s.palet.map (θ.mul X Y).hom (s.palet.wr x (θ Y))
  refine ⟨D.map _ (D.wr h.1 _),?_⟩
  have q : r.e.showCut.sb ((r.e.port.pull θ).cyl Y (r.e.take x)) = v := by
    rw [Porthole.pull_cyl,slot,r.e.showCut.cyl,r.e.sb_take (r.exhibits h.1)]
    rfl
  change c.link.sb ((G.port.pull F).cyl Y b) = r.picked.sb (r.e.take v)
  rw [c.link.cyl,h.2,← r.picked.cyl, ← q,r.e.take_sb]

end Round.Signal
end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
