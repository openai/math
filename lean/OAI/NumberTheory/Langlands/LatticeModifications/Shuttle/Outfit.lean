module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Postage
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quay

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

/-!
## Packet wrappers in through MX
-/

@[expose] public section

open PIT

variable {I : Type} {M : Machine I}

/-- Eventual two-sided, free of stored data. Think composed passive spectator
isomorphisms and packet permutations; no viewer dependency. -/
structure Wrap (U : UFrame I) (a p : Batch M.N) where
  there : MX M a p
  back : MX M p a
  cancel : (there.seq back).Same U (MX.id _ _)
  cancel' : (back.seq there).Same U (MX.id _ _)
  uses (r) : there.Uses U r
  uses' (r) : back.Uses U r

namespace Wrap

variable {U : UFrame I} {a b c p q t : Batch M.N}
  (A : Wrap U a p) (B : Wrap U b q) (C : Wrap U c t)

def symm : Wrap U p a :=
  ⟨A.back,A.there,A.cancel',A.cancel,A.uses',A.uses⟩

lemma cancel_seq (f : MX M a q) :
    (A.there.seq (A.back.seq f)).Same U f := by
  simpa only [MX.assoc, MX.id_seq] using A.cancel.seq (.refl f)

def cast (f : MX M p q) : MX M a b :=
  A.there.seq (f.seq B.back)

lemma cast_uses {r} {f : MX M p q} (h : f.Uses U r) :
    (A.cast B f).Uses U r :=
  (A.uses _).seq (h.seq (B.uses' _))

lemma cast_id : (A.cast A (MX.id _ _)).Same U (MX.id _ _) := by
  simpa only [cast, MX.id_seq] using A.cancel

lemma cast_same {f g : MX M p q} (h : f.Same U g) :
    (A.cast B f).Same U (A.cast B g) :=
  (MX.Same.refl A.there).seq (h.seq (.refl _))

lemma cast_seq (f : MX M p q) (g : MX M q t) :
    ((A.cast B f).seq (B.cast C g)).Same U (A.cast C (f.seq g)) := by
  simp only [cast, MX.assoc]
  exact (MX.Same.refl _).seq ((MX.Same.refl _).seq (B.symm.cancel_seq _))

def rib (d : Rib a p) : Wrap U a p where
  there := d.hom
  back := d.inv
  cancel := by rw [d.hom_inv]
  cancel' := by rw [d.inv_hom]
  uses _ := d.uses_hom
  uses' _ := d.uses_inv

def trans (P : Wrap U p q) : Wrap U a q where
  there := A.there.seq P.there
  back := P.back.seq A.back
  cancel := by
    rw [MX.assoc]
    exact ((MX.Same.refl _).seq (P.cancel_seq _)).trans A.cancel
  cancel' := by
    rw [MX.assoc]
    exact ((MX.Same.refl _).seq (A.symm.cancel_seq _)).trans P.cancel'
  uses r := (A.uses r).seq (P.uses _)
  uses' r := (P.uses' r).seq (A.uses' _)

def wl (q : Batch M.N) : Wrap (M := M) U (q.mul a) (q.mul p) where
  there := A.there.wl q
  back := A.back.wl q
  cancel := by simpa only [MX.wl_seq, MX.wl_id] using A.cancel.wl q
  cancel' := by simpa only [MX.wl_seq, MX.wl_id] using A.cancel'.wl q
  uses r := (A.uses r).wl q
  uses' r := (A.uses' r).wl q

def wr (q : Batch M.N) : Wrap (M := M) U (a.mul q) (p.mul q) where
  there := A.there.wr q
  back := A.back.wr q
  cancel := by simpa only [MX.wr_seq, MX.wr_id] using A.cancel.wr q
  cancel' := by simpa only [MX.wr_seq, MX.wr_id] using A.cancel'.wr q
  uses r := (A.uses r).wr q
  uses' r := (A.uses' r).wr q

end Wrap

end

/-!
## Issue and collect posted arrows
-/

@[expose] public section

open _root_.CategoryTheory PIT Supply Filter Yard

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}
  {P : Grain M.N → Prop} {r z : Region M} {a b : Yard U v z P}

/-- Storage receipt. -/
def StoredAt (r : Region M) (x : a ⟶ b) : Prop :=
  ∀ᶠ i in U.f, (v.lamp i).eye.store.Supports (r i) (year x i).arr

namespace Posted

variable {x y : a ⟶ b} {f g : MX M a.box b.box}

lemma unique (p : Posted x f) (q : Posted y f) : x = y := by
  apply beam_ext
  filter_upwards [p, q] with _ s t
  exact s.symm.trans t

lemma same_flood (p : Posted x f)
    (h : ∀ᶠ i in U.f, flood v f i = flood v g i) : Posted x g := by
  filter_upwards [p, h] with _ s t
  exact t.symm.trans s

lemma same (p : Posted x f) (h : MX.Same U f g) : Posted x g :=
  p.same_flood (flood_same v h)

lemma stored (p : Posted x f) (h : f.Uses U r) : StoredAt r x := by
  filter_upwards [p, h] with i s t
  change Stored.Supports _ _ ((beam x i).at () ()).arr
  rw [← s]
  exact (v.lamp i).eye.supports_map (t _ _ _)

lemma issue (h : f.Uses U z) (w : a.Forward b) :
    ∃ x : a ⟶ b, Posted x f := by
  have k : ∀ᶠ i in U.f, Safe v z a.grain b.grain i ((flood v f i).at () ()) := by
    filter_upwards [h, w] with i s t
    exact ⟨(v.lamp i).eye.supports_map (s _ _ _), fun e => (e t).elim⟩
  refine ⟨hom a b _ k, ?_⟩
  filter_upwards [year_hom a b _ k] with i e
  apply Mat.ext; rintro ⟨⟩ ⟨⟩
  exact e.symm

end Posted

/-- Rich eyes lift roomwise. -/
lemma StoredAt.collect {x : a ⟶ b} (h : StoredAt r x)
    (bank : ∀ᶠ i in U.f, (M.bench i).S.Bank (r i))
    (rich : ∀ᶠ i in U.f, (v.lamp i).eye.Rich) :
    ∃ f, Posted x f ∧ f.Uses U r := by
  obtain ⟨d,k⟩ := U.eventually_exists.mp (((rich.and bank).and h).mono fun _ t =>
    t.1.1.onto_bank t.1.2 t.2)
  let s : Shoot M a.grain b.grain := fun i => Car.mk (d i)
  refine ⟨s.mx,?_,?_⟩
  · filter_upwards [k] with i t
    apply Mat.ext; rintro ⟨⟩ ⟨⟩
    exact t.1
  · filter_upwards [k] with i t
    exact fun _ _ _ => t.2

end

/-!
## Outfitting visitors with packet translations

An Outfit translates each grain in a lot by the same batch on the right, with a wrapper identifying the tensor batch with the new grain's box. If the eventual width ordering survives, all visitor assignments have a functorial translation. Arrows of outfits (spare-supported, monotone widths) give natural transformations of translations.
-/

@[expose] public section

open _root_.CategoryTheory PIT Supply Filter Yard Parking

variable {I : Type} {M : Machine I} {H : Hedge M}
  {v : Viewer M} {s : Lot H}

/-- Translation by a batch, dressed with wrappers for each lot object. -/
structure Outfit (s : Lot H) (v : Viewer M) where
  batch : PIT.Batch M.N
  obj : s.yard v → Raw H v
  belt (a : s.yard v) : Wrap H.st.U (obj a).box (a.box.mul batch)
  mono {a b : s.yard v} : a.Forward b → (obj a).Forward (obj b)

namespace Outfit

variable {a b c : s.yard v}
  (h : Hinged H v) (p : Spot H.st.U H.region)

abbrev Arrived (f : a ⟶ b) (u : MX M a.box b.box) :=
  Posted ((s.visit v p).map f) u

include h in
lemma reach (f : a ⟶ b) :
    ∃ u, Arrived p f u ∧ u.Uses H.st.U p.bay :=
  StoredAt.collect (Lot.docked p f)
    (.of_forall fun i => ⟨_,le_refl ((M.bench i).S.act (p.drive i) ⊤)⟩) h.rich

variable (o : Outfit s v)

def wire (a b : s.yard v) (u : MX M a.box b.box) : MX M (o.obj a).box (o.obj b).box :=
  (o.belt a).cast (o.belt b) (u.wr o.batch)

/-- g is the requested translation of the visit of f. -/
def Sent (f : a ⟶ b) (g : o.obj a ⟶ o.obj b) : Prop :=
  ∀ ⦃u⦄, Arrived p f u → Posted g (o.wire a b u)

lemma sent_of {f : a ⟶ b} {g : o.obj a ⟶ o.obj b} {u}
    (i : Arrived p f u) (j : Posted g (o.wire a b u)) :
    o.Sent p f g := by
  intro w k
  apply j.same_flood
  have agr : ∀ᶠ t in H.st.U.f, flood v u t = flood v w t := Posted.agree i k
  filter_upwards [agr] with _ e
  simp only [wire, Wrap.cast, flood_seq, flood_wr]
  rw [e]

include h in
lemma exists_sent (f : a ⟶ b) : ∃ g, o.Sent p f g := by
  by_cases z : f = 0
  · subst f
    refine ⟨0, o.sent_of p (u := 0) ?_ ?_⟩
    · rw [Arrived, Functor.map_zero]
      exact .zero ..
    · simp only [wire, MX.wr_zero, Wrap.cast, MX.zero_seq, MX.seq_zero]
      exact .zero ..
  obtain ⟨u,i,k⟩ := reach h p f
  have m : (o.wire a b u).Uses H.st.U H.region :=
    Wrap.cast_uses _ _ ((k.mono p.inside).wr _)
  obtain ⟨g,j⟩ := Posted.issue m (o.mono (forward z))
  exact ⟨_,o.sent_of p i j⟩

def route (h : Hinged H v) (p : Spot H.st.U H.region) (f : a ⟶ b) :=
  (o.exists_sent h p f).choose

lemma sends {f : a ⟶ b} {u} (i : Arrived p f u) :
    Posted (o.route h p f) (o.wire a b u) :=
  (o.exists_sent h p f).choose_spec i

lemma stored (f : a ⟶ b) : StoredAt p.bay (o.route h p f) := by
  obtain ⟨_,i,k⟩ := reach h p f
  exact (o.sends h p i).stored (Wrap.cast_uses _ _ (k.wr _))

/-- After visit, translate. -/
def lift : s.yard v ⥤ Raw H v where
  obj := o.obj
  map := o.route h p
  map_id a := by
    have i : Arrived p (𝟙 a) (MX.id _ _) := by
      rw [Arrived, CategoryTheory.Functor.map_id]; exact .id _
    refine Posted.unique ((o.sends h p i).same ?_) (.id _)
    rw [wire, MX.wr_id]
    exact Wrap.cast_id _
  map_comp {a b c} f g := by
    obtain ⟨u,i,_⟩ := reach h p f
    obtain ⟨w,j,_⟩ := reach h p g
    have k : Arrived p (f ≫ g) (u.seq w) := by
      rw [Arrived, Functor.map_comp]
      exact Posted.seq i j
    refine (o.sends h p k).unique (((o.sends h p i).seq (o.sends h p j)).same ?_)
    unfold wire
    rw [MX.wr_seq]
    exact Wrap.cast_seq ..

instance : (o.lift h p).Additive where
  map_add := by
    intro a b f g
    change o.route h p (f+g) = o.route h p f + o.route h p g
    obtain ⟨u,i,_⟩ := reach h p f
    obtain ⟨w,j,_⟩ := reach h p g
    have k : Arrived p (f+g) (u+w) := by
      rw [Arrived, Functor.map_add]
      exact Posted.add i j
    apply (o.sends h p k).unique
    rw [wire, Wrap.cast, MX.wr_add, MX.add_seq, MX.seq_add]
    exact (o.sends h p i).add (o.sends h p j)

def base (s : Lot H) (v : Viewer M) : Outfit s v where
  batch := .unit _
  obj a := (s.into v).obj a
  belt a := (Wrap.rib (.right a.box)).symm
  mono g := g

lemma wire_base (a b : s.yard v) (u : MX M a.box b.box) :
    (base s v).wire a b u = u := by
  change (PIT.Rib.right a.box).inv.seq ((u.wr _).seq (PIT.Rib.right b.box).hom) = u
  rw [← PIT.Rib.right_nat, ← MX.assoc, Rib.inv_hom, MX.id_seq]

lemma route_base (f : a ⟶ b) :
    (base s v).route h p f = (s.visit v p).map f := by
  obtain ⟨u,i,_⟩ := reach h p f
  apply ((base s v).sends h p i).unique
  rw [wire_base]
  exact i

variable (d e : Outfit s v)

/-- Extend an MX between batches of two outfits to MX between dressed cells. -/
def stripe (f : MX M o.batch d.batch) (a : s.yard v) :
    MX M (o.obj a).box (d.obj a).box :=
  (o.belt a).cast (d.belt a) (f.wl a.box)

/-- Criterion for a natural transformation of outfits. -/
structure Tagged (f : MX M o.batch d.batch) : Prop where
  uses : f.Uses H.st.U p.spare
  forward (a : s.yard v) : (o.obj a).Forward (d.obj a)

namespace Tagged

variable {o d e p} {t : MX M o.batch d.batch} (w : o.Tagged p d t)

include w

lemma post (a : s.yard v) :
    ∃ f : o.obj a ⟶ d.obj a, Posted f (o.stripe d t a) :=
  Posted.issue (Wrap.cast_uses _ _ ((w.uses.mono p.sub).wl _)) (w.forward _)

def edge (a : s.yard v) : o.obj a ⟶ d.obj a :=
  (w.post a).choose

lemma posts (a) : Posted (w.edge a) (o.stripe d t a) :=
  (w.post a).choose_spec

lemma naturality (f : a ⟶ b) :
    o.route h p f ≫ w.edge b = w.edge a ≫ d.route h p f := by
  obtain ⟨u,i,k⟩ := reach h p f
  refine Posted.unique ((o.sends h p i).seq (w.posts b))
    (((w.posts a).seq (d.sends h p i)).same ?_)
  unfold stripe wire
  refine (Wrap.cast_seq ..).trans (MX.Same.trans ?_ (Wrap.cast_seq ..).symm)
  exact Wrap.cast_same _ _ (k.interchange w.uses p.fresh).symm

def trans : o.lift h p ⟶ d.lift h p where
  app := w.edge
  naturality _ _ := w.naturality h

omit w in
def kickoff {u} (r : (base s v).Tagged p d u) :
    s.visit v p ⟶ d.lift h p where
  app := r.edge
  naturality a b f := by
    have k := r.naturality h f
    rw [route_base] at k
    exact k

omit w in
lemma edge_id {u} (r : o.Tagged p o u) (id : u.Same H.st.U (MX.id _ _)) (a) :
    r.edge a = 𝟙 _ := by
  refine Posted.unique ((r.posts a).same ?_) (.id _)
  refine (Wrap.cast_same _ _ (id.wl _)).trans ?_
  rw [MX.wl_id]
  exact Wrap.cast_id _

lemma edge_seq {j k} (r : d.Tagged p e j) (z : o.Tagged p e k)
    (seq : (t.seq j).Same H.st.U k) (a) :
    w.edge a ≫ r.edge a = z.edge a := by
  refine Posted.unique (((w.posts a).seq (r.posts a)).same ?_) (z.posts a)
  refine (Wrap.cast_seq ..).trans (Wrap.cast_same _ _ ?_)
  rw [← MX.wl_seq]
  exact seq.wl _

end Tagged
end Outfit

end

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
