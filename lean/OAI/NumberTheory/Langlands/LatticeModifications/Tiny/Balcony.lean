module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Pit

/-!
# Paid seats

Lift a horizontal road Probe through the peak prefix. Bring
Origin and Receipt together on the public white-width domain.
Use one witness per edge of the resulting pad.

We do not need origin to agree with a paid formula on every
arrow crossing low seats. For a mixed step with nonzero seed
component, the intermediate seat after the seed part alone
is public too.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}
  {o : Opera x y v U w}

open _root_.CategoryTheory DG

variable {σ : Type} {d : Road x σ}

lemma Ushers.wide (u : Ushers o) (d : Road x σ) : Wide (d.opened w) := by
  intro s t f h p
  change x.F.White (0 + s.grain.width + _) → x.F.White (0 + t.grain.width + _)
  rw [zero_add,zero_add]
  intro white
  refine ⟨fun i g => ?_,white.nonneg.trans (add_le_add_left (u.forward h) _), fun r hr => ?_⟩
  · have e := white.supports _ g
    rw [Pi.add_apply,(u.support t _ g).trans (u.support s _ g).symm]; exact e
  · obtain ⟨i,hi⟩ := white.positive r hr
    exact ⟨i, hi.trans_le (add_le_add_left (u.forward h _) _)⟩

-- Faster unification of enhanced pack and vertex components
set_option backward.isDefEq.lazyProjDelta false

-- As in Rees.Concourse (Deck.Good.lifts).
private theorem Road.Good.lift [RoofLaw] (g : d.Good) :
    ∃ F : (Probe.cat ℚ d.d x.test.T).Obj, Probe.lines F = d.f ⋙ x.test.gen := by
  have := g.add
  let F : Enh (cpx d.Line) x.test.T := x.test.q.comp (cpx.map d.f).enh
  have k (p i) {h : ℚ} (hh : 0 ≤ h) : Limits.IsZero (F.ob (Probe.ks d.d p i hh)) := by
    change Limits.IsZero (x.test.q.ob ((cpx.map d.f).obj (Cube.tot _)))
    rw [Cube.map_tot]
    exact x.test.null_iff.mp (g.koszul p i hh)
  refine ⟨Probe.ofKS F (fun p i _ => k p i), ?_⟩
  rw [Probe.lines_ofKS]
  unfold F
  rw [DGCat.Obj.comp_h,Strict.enh_h,← Functor.assoc,cpx.ι_map]
  rfl

abbrev Platform (o : Opera x y v U w) (d : Road x σ) :=
  (Probe.cat ℚ d.d o.Test.T).Obj

variable (t : Ticket o) (F : Platform o d)

structure Rail where
  iso (p : d.Line) :
    (Probe.lines F).obj p ≅ o.Test.gen.obj (t.libretto (d.f.obj p))
  via {p q : d.Line} (f : p ⟶ q) (m)
    (go : x.edict.program.Go false (d.f.obj p).val (d.f.obj q).val m)
    (e : x.edict.program.arrow _ _ m = d.f.map f) :
    (Probe.lines F).map f ≫ (iso q).hom =
      (iso p).hom ≫ o.Test.gen.map ((v.edict o.P.bids).program.arrow _ _
        (t.change (a := d.f.obj p) (b := d.f.obj q) m))

section
variable {C : Type} [SmallCategory C]

private lemma paste {s t b r w d : C} {f : s ⟶ t} {g : t ⟶ b} {f' : r ⟶ w} {g' : w ⟶ d}
    {a : s ⟶ r} {k : t ⟶ w} {c : b ⟶ d}
    (h : a ≫ f' = f ≫ k) (i : k ≫ g' = g ≫ c) :
    a ≫ f' ≫ g' = (f ≫ g) ≫ c := by
  rw [← Category.assoc,h,Category.assoc,i,Category.assoc]
private lemma paste_iso {A : Type} [SmallCategory A] {F G : A ⥤ C} (j : F ≅ G)
    {p q : A} (f : p ⟶ q) {b d : C} {x : G.obj p ≅ b} {y : G.obj q ≅ d} {h : b ⟶ d}
    (r : G.map f ≫ y.hom = x.hom ≫ h) :
    F.map f ≫ (j.app q ≪≫ y).hom = (j.app p ≪≫ x).hom ≫ h :=
  paste (j.hom.naturality f) r
end

theorem Ushers.rail [RoofLaw] (u : Ushers o) (g : d.Good) :
    ∃ F : Platform o d, Nonempty (Rail t F) := by
  obtain ⟨P,h⟩ := g.lift
  obtain ⟨A,_,i,e⟩ := u.boost t
  let j : Probe.lines (A.comp P) ≅ (d.f ⋙ x.test.gen) ⋙ A.h :=
    eqToIso (by rw [Probe.lines_comp,h])
  refine ⟨A.comp P, ⟨fun p => j.app p ≪≫ i _, ?_⟩⟩
  intro p q f m go ef
  have k : ((d.f ⋙ x.test.gen) ⋙ A.h).map f =
      A.h.map (x.test.gen.map (x.edict.program.arrow _ _ m)) := by
    rw [Functor.comp_map,Functor.comp_map,ef]
  exact paste_iso j f ((congrArg (· ≫ (i _).hom) k).trans (e _ _ _ go))

variable [Serre.Available.{0}]
  {A : Mint o.hearer.heart} {N : Mint o.P.reader.heart}
  {X : Show w.Seed A.metal d.d}
  {G : Enh (cpx w.Seed) (o.Test.Rep N.metal.C)}

abbrev Balcony (o : Opera x y v U w) {N : Mint o.P.reader.heart}
    (G : Enh (cpx w.Seed) (o.Test.Rep N.metal.C)) :=
  w.Origin o.p o.P.bids o.P.reader o.z N G

abbrev mansion (G : Enh (cpx w.Seed) (o.Test.Rep N.metal.C)) (s : w.Seed) :=
  G.ob ((cpx.ι _).obj s)

abbrev vista (G : Enh (cpx w.Seed) (o.Test.Rep N.metal.C)) :
    Show w.Seed N.metal d.d :=
  (F.pre N.metal.C).enh.comp G

abbrev rowShow {M : Metal} (Y : Show w.Seed M d.d) (s : w.Seed) :=
  Probe.lines (Y.ob ((cpx.ι _).obj s))

abbrev seatMap {M : Metal} (Y : Show w.Seed M d.d)
    {s s' : w.Seed} (f : s ⟶ s') (p : d.Line) :=
  ((Probe.panel ℚ d.d M.C).obj p).map (Y.h.map ((cpx.ι _).map f))

lemma seat_vista {s s' : w.Seed} (f : s ⟶ s') (p : d.Line) :
    seatMap (vista F G) f p =
      atV (G.h.map ((cpx.ι _).map f)) ((Probe.lines F).obj p) := by
  unfold seatMap vista
  rw [DGCat.Obj.comp_h_map, Strict.enh_h_map]
  exact atV_pre ..

lemma row_vista (s : w.Seed) :
    rowShow (vista F G) s = Probe.lines F ⋙ (mansion G s).h :=
  Probe.lines_comp ..

variable {t F} (rail : Rail t F) (g : d.Good)
  (back : Balcony o G)

def balconySeat (s : w.Seed) (p : d.Line) (h : d.opened w s p) :
    (rowShow (vista F G) s).obj p ≅
      N.up.obj (o.P.reader.obj (t.program (g.poster s p h))) :=
  (mansion G s).h.mapIso (rail.iso p) ≪≫ back.iso s _ (t.pair (g.poster s p h))

lemma balconySeed {s s' : w.Seed} (p : d.Line) (h h')
    (f : s ⟶ s') (r : w.hedge.Arrow s.grain s'.grain) (e : Kiosk.Represents r f) :
    seatMap (vista F G) f p ≫ (balconySeat rail g back s' p h').hom =
      (balconySeat rail g back s p h).hom ≫ N.up.map
        (o.P.reader.map (t.program (g.poster s p h)) (t.program (g.poster s' p h'))
          (t.seedMap (g.role p) (s := s) (s' := s') r)) := by
  rw [seat_vista]
  exact paste (atV_nat (G.h.map ((cpx.ι _).map f)) (rail.iso p).hom).symm
    (back.seed _ (t.pair (g.poster s p h)) (t.pair (g.poster s' p h')) r f e)

omit [Serre.Available] in
private lemma ft {J K : Type} [SmallCategory J] [SmallCategory K] {a b : J ⥤ K}
    (h : a = b) {p q} (f : p ⟶ q) :
    a.map f ≍ b.map f := by cases h; rfl

omit [Serre.Available] in
private lemma mirrors {J K : Type} [SmallCategory J] [SmallCategory K]
    (j : J ⥤ K) {a b c d : J} {f : a ⟶ b} {r : c ⟶ d} {i : a ⟶ c} {k : b ⟶ d}
    (e : f ≫ k = i ≫ r) :
    j.map f ≫ j.map k = j.map i ≫ j.map r := by rw [← j.map_comp,e,j.map_comp]

lemma balconyLine (u : Ushers o) (s : w.Seed) {p q : d.Line} (h h')
    (f : p ⟶ q) (m)
    (go : x.edict.program.Go false (d.f.obj p).val (d.f.obj q).val m)
    (e : x.edict.program.arrow _ _ m = d.f.map f) :
    (rowShow (vista F G) s).map f ≫ (balconySeat rail g back s q h').hom =
      (balconySeat rail g back s p h).hom ≫ N.up.map
        (o.P.reader.map (t.program (g.poster s p h)) (t.program (g.poster s q h'))
          (t.lineMap (g.role p) (g.role q) s m)) := by
  have k : (rowShow (vista F G) s).map f =
      (mansion G s).h.map ((Probe.lines F).map f) :=
    eq_of_heq (ft (row_vista F s) f)
  rw [k]
  exact paste (mirrors _ (rail.via f m go e))
    (back.packet s _ _ (t.pair (g.poster s p h)) (t.pair (g.poster s q h')) _
      (u.go t _ _ m go))

omit [Serre.Available] in
private lemma stalls_map {M : Metal} (Y : Show w.Seed M d.d) {p q : Pad (d.opened w)}
    (f : p ⟶ q) :
    (stalls _ Y).map f = seatMap Y f.s p.x ≫ (rowShow Y q.s).map f.x :=
  (seating _).glance_step Y f

omit [Serre.Available] in
private lemma stall_shut {H : Heart} (N : Mint H) (Y : Show w.Seed N.metal d.d)
    {p q : Pad (d.opened w)} (f : p ⟶ q) (e : f.s = 0) {a b : H.C}
    (i : (stalls _ Y).obj p ⟶ N.up.obj a)
    (j : (stalls _ Y).obj q ⟶ N.up.obj b) :
    (stalls _ Y).map f ≫ j = i ≫ N.up.map (0 : a ⟶ b) := by
  rw [stalls_map]
  have z : seatMap Y f.s p.x = 0 := by
    have : ((Probe.panel ℚ d.d N.metal.C).obj p.x).Additive :=
      inferInstanceAs (((vert N.metal.C (Probe.corner d.d p.x.level)).h).Additive)
    rw [seatMap,e,Functor.map_zero,Functor.map_zero,Functor.map_zero]
  erw [z,Limits.zero_comp,Limits.zero_comp,Functor.map_zero,Limits.comp_zero]

omit [Serre.Available] in
private lemma combine {H : Heart} (N : Mint H) (Y : Show w.Seed N.metal d.d)
    {p q : Pad (d.opened w)} (f : p ⟶ q) {a b c : H.C}
    {i : (rowShow Y p.s).obj p.x ⟶ N.up.obj a}
    {j : (rowShow Y q.s).obj p.x ⟶ N.up.obj b}
    {k : (rowShow Y q.s).obj q.x ⟶ N.up.obj c}
    {r : a ⟶ b} {s : b ⟶ c}
    (one : seatMap Y f.s p.x ≫ j = i ≫ N.up.map r)
    (two : (rowShow Y q.s).map f.x ≫ k = j ≫ N.up.map s) :
    (stalls _ Y).map f ≫ k = i ≫ N.up.map (r ≫ s) := by
  rw [stalls_map,N.up.map_comp]
  exact (paste one.symm two.symm).symm

variable (u : Ushers o) {H : Heart} {c : Band o H} (tune : Tuned c)
private theorem composed (b : Tuned c) (t : Ticket o) (p q r : Poster x w)
    {f g k m}
    (e : c.plays t (i := p) (j := q) ((c.left t).map f) ((c.right t).map g))
    (d : c.plays t (i := q) (j := r) ((c.left t).map k) ((c.right t).map m)) :
    c.plays t (i := p) (j := r) ((c.left t).map (f ≫ₐ k)) ((c.right t).map (g ≫ₐ m)) := by
  rw [AF.map_seq,AF.map_seq]
  exact b.good.score.seq e d

include rail back u tune

theorem seated (r : Receipt w d o.hearer A X) :
    Recital (g.post (w := w)) c A N X t (vista F G) := by
  refine ⟨fun p => r.iso _ _ p.ok,
    fun p => balconySeat rail g back _ _ p.ok, ?_⟩
  intro p q f
  by_cases z : f.s = 0
  · refine ⟨0,0, stall_shut A X f z _ _, stall_shut N (vista F G) f z _ _, ?_⟩
    erw [AF.map_zero,AF.map_zero]
    exact tune.zero t _ _
  have mid := u.wide d f.s z _ p.ok
  obtain ⟨witness,rep,sq⟩ := r.seed f.s z p.x p.ok mid
  obtain ⟨m,go,eq,line⟩ := r.line q.s f.x mid q.ok
  refine ⟨_,_, combine A X f sq line,
    combine N (vista F G) f
      (balconySeed rail g back p.x p.ok mid f.s witness rep)
      (balconyLine rail g back u q.s mid q.ok f.x m go eq), ?_⟩
  exact composed tune t (g.post p) (g.poster q.s p.x mid) (g.post q)
    (tune.seed t (g.role p.x) p.s q.s witness p.ok mid)
    (tune.line t (g.role p.x) (g.role q.x) q.s m go mid q.ok)

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
