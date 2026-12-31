module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.OnAir
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Campus.Terminal

/-!
# Decoding record-preservation as a push
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet

variable {L : ℝ} {f : Fixture L} {v w : Venue f}
variable {t : Terrain} {σ τ : Roster} {s : League f t} {D E : Desk t}

namespace Desk.Spokes

variable (h : D.Spokes)
include h

lemma zero (p) {k} (x : (D.wheel p).pred k) :
    D.turn p 0 x = x := by
  have e : D.turn p 0 = .id _ :=
    (h p).unique _ _ (fun _ => by rw [D.turn_read,zero_add]; rfl)
  rw [e]; rfl

lemma add (p i j) {k} (x : (D.wheel p).pred k) :
    D.turn p (i+j) x = D.turn p i (D.turn p j x) := by
  have e : D.turn p (i+j) = (D.turn p i).comp (D.turn p j) :=
    (h p).unique _ _ (fun _ => by
      rw [RankPP.Emb.comp_app,D.turn_read,D.turn_read,D.turn_read,add_assoc])
  rw [e]; rfl

lemma turn (u : D.Push E) (p i) {k} (x : (D.wheel p).pred k) :
    u.w p (D.turn p i x) = E.turn p i (u.w p x) := by
  have e : (u.w p).comp (D.turn p i) = (E.turn p i).comp (u.w p) :=
    (h p).unique _ _ (fun _ => by
      rw [RankPP.Emb.comp_app, RankPP.Emb.comp_app,D.turn_read,u.w_read,u.w_read,E.turn_read])
  rw [← RankPP.Emb.comp_app,e]; rfl

end Desk.Spokes

def Desk.Push.spellRoster (u : D.Push E) : Spell D.roster E :=
  ⟨u.f.app,u.s.app,u.h.app,u.f_sf,u.s_hs⟩

namespace Recital

variable {R : Arith} {P : PrimePlaces R} {T : ETape P L}

def restrict (b : Recital E T) (u : D.Push E) : Recital D T where
  generic X w := (b.generic X w).comp u.f.toHom
  localAt p X w a z := (b.localAt p X w a z).comp (u.w p).toHom

lemma restrict_glyph (b : Recital E T) (u : D.Push E) {k} (x : D.F.pred k) :
    (b.restrict u).glyph x = b.glyph (u.f x) := rfl

lemma restrict_joint (b : Recital E T) (u : D.Push E) (p) {k} (x : (D.wheel p).pred k) :
    (b.restrict u).joint p x = b.joint p (u.w p x) := rfl

lemma restrict_ink (b : Recital E T) (u : D.Push E) (p) {k} (x : D.S.pred k) :
    (b.restrict u).ink p x = b.ink p (u.s x) := by
  funext i; rw [ink,restrict_joint,u.w_read]; rfl

lemma Laws.restrict {b : Recital E T} (h : b.Laws) (d : D.Spokes) (u : D.Push E) :
    (b.restrict u).Laws where
  rank x X w := by rw [restrict_glyph,h.rank,u.f.rk_app]
  length p _ x X w _ _ hab := by rw [restrict_joint,h.length _ _ _ _ hab,(u.w p).rk_app]
  warm := by
    have e : (b.restrict u).paint = b.paint.pull u.spellRoster.map := by
      rw [paint,Paint.pull]
      congr 1
      funext p k x
      exact b.restrict_ink u p x
    rw [e]
    exact h.warm.pull _
  turning p _ x := by
    have e : (b.restrict u).turning p x = b.turning p (u.w p x) := by
      funext i; rw [Recital.turning,restrict_joint,d.turn u]; rfl
    rw [e]
    exact h.turning p _
  switch j := by rw [restrict_glyph,restrict_ink,restrict_ink]; exact h.switch (u.switch j)

end Recital

def Broadcast.restrict (b : Broadcast v E) (d : D.Spokes) (u : D.Push E) :
    Broadcast v D :=
  ⟨_,b.showAt.restrict u,b.valid,b.unit,b.laws.restrict d u⟩

lemma ppCompl {S T : RankPP Mat} (j : S.Hom T) {k} {x y : S.pred k} (h : IsCompl x y) :
    IsCompl (j x) (j y) := by
  constructor
  · rw [disjoint_iff,← j.app_inf,h.inf_eq_bot,j.app_bot]
  · rw [codisjoint_iff,← j.app_sup,h.sup_eq_top,j.app_top]

namespace Spell

lemma dense_self (D : Desk t) (h : D.Spokes) : (self D).Fills where
  v := Loads.of_surj (fun _ x => ⟨x,rfl⟩)
  s := Loads.of_surj (fun _ x => ⟨x,rfl⟩)
  h := Loads.of_surj (fun _ x => ⟨x,rfl⟩)
  wheel := h

lemma sf_eval (d : Spell σ D) {k} (e : PPTerm σ.S k) :
    D.sf (e.eval d.s) = d.gen (e.rename σ.sv) := by
  rw [D.sf.toHom.app_eval_term,gen,PPTerm.eval_rename]
  simp_rw [d.sv]

lemma hf_eval (d : Spell σ D) {k} (e : PPTerm σ.H k) :
    D.hf (e.eval d.h) = d.gen (e.rename σ.hv) := by
  rw [D.hf.toHom.app_eval_term,gen,PPTerm.eval_rename]
  simp_rw [Roster.hv,d.sv,d.hs]
  rfl

def pull (d : Spell σ D) (m : τ.Map σ) : Spell τ D where
  v x := d.v (m.v x)
  s x := d.s (m.s x)
  h x := d.h (m.h x)
  sv _ := by rw [m.v_sv,d.sv]
  hs _ := by rw [m.s_hs,d.hs]

end Spell

/-- A push realizes a spell on the full roster of a desk. -/
structure Desk.Push.Decodes (j : D.Push E) (d : Spell D.roster E) : Prop where
  v {k} (x : D.F.pred k) : j.f x = d.v x
  s {k} (x : D.S.pred k) : j.s x = d.s x
  h {k} (x : D.H.pred k) : j.h x = d.h x

namespace Broadcast

lemma decode (hL : t.L ≤ L) (sp : D.Spokes)
    {x : Broadcast v D} {y : Broadcast w E} (hy : y.firm)
    {d : Spell D.roster E}
    (sub : x.full.Record ⊆ (y.film d).Record) :
    ∃ j : D.Push E, j.Decodes d := by
  have fr := Spell.dense_self D sp
  have gen {k} (e : PPTerm D.roster.V k) :
      rk (d.gen e) = rk ((Spell.self D).gen e) := gen_match hL sub e
  obtain ⟨jf,f⟩ := fr.v.emb E.F.toRankPP d.v gen
  obtain ⟨js,g⟩ := fr.s.emb E.S.toRankPP d.s (by
    intro k e
    rw [← E.sf.rk_app,← D.sf.rk_app,d.sf_eval,(Spell.self D).sf_eval,gen])
  obtain ⟨jh,h⟩ := fr.h.emb E.H.toRankPP d.h (by
    intro k e
    rw [← E.hf.rk_app,← D.hf.rk_app,d.hf_eval,(Spell.self D).hf_eval,gen])
  choose jw l using fun p => (fr.wheel p).emb (E.wheel p).toRankPP
    (d.pitched p) (joint_match hL sub p)
  change ∀ {k} (a : D.F.pred k), jf a = d.v a at f
  change ∀ {k} (a : D.S.pred k), js a = d.s a at g
  change ∀ {k} (a : D.H.pred k), jh a = d.h a at h
  refine ⟨⟨jh,js,jf,jw,?_,?_,?_,?_⟩,⟨f,g,h⟩⟩
  · intro k a
    rw [g,h]
    exact d.hs a
  · intro k a
    rw [f,g]
    exact d.sv a
  · intro p i k a
    rw [g]
    exact l p (i,a)
  · intro p i u v t z
    apply Recital.Strict.reflect hy (ppCompl js.toHom (D.switch_compl z))
    rw [f,g,g]
    have m : .split p i u v t ∈ x.full.Record := x.laws.switch z
    exact @sub (.split p i u v t) m

end Broadcast

lemma cast_decode (hL : t.L ≤ L) (K : s.campus.Kiosk)
    {x : Broadcast v K.toDesk} (plays : x.Plays K)
    (c : Cast s w σ) (m : K.toDesk.roster.Map σ)
    (sub : x.full.Record ⊆ (c.film.pull m).Record) :
    ∃ j : K.Push c.K, j.Decodes (c.d.pull m) ∧ Campus.Saves K c.K j := by
  change x.full.Record ⊆ (c.b.film (c.d.pull m)).Record at sub
  obtain ⟨j,h⟩ := Broadcast.decode hL (League.spokes K) c.firm sub
  refine ⟨j,h,?_⟩
  intro ε B z p
  rw [c.native,h.v]
  exact @sub (.pay ε B z) (plays p)

namespace League.OnAir

/-- Any family can be brought to a common venue, still playing all budgets. -/
lemma simul (h : s.OnAir) {I : Type} (K : I → s.campus.Kiosk) :
    ∃ w, s.Member w ∧ ∀ i, ∃ y : Broadcast w (K i).toDesk, y.Plays (K i) := by
  choose v m x plays using fun i => Broadcast.exists_plays (K i)
  obtain ⟨w,n,r⟩ := h.jointly (fun i => (x i).full)
    (fun i => (x i).hot _) m
  refine ⟨w,n,fun i => ?_⟩
  obtain ⟨c,sub⟩ := r i
  obtain ⟨j,_,save⟩ := cast_decode h.le (K i) (plays i) c (Spell.self _).map sub
  refine ⟨c.b.restrict (spokes _) j, ?_⟩
  intro ε B z p
  have q := save p
  rw [c.native] at q
  exact q

end League.OnAir

end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Terminal limits
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Filter
open scoped Topology

variable {L : ℝ} {f : Fixture L} {t : Terrain} {s : League f t}
variable {σ : Roster} {I : Type}

lemma League.OnAir.gather (h : s.OnAir) (l : Filter I) [l.NeBot]
    {v : I → Venue f} (m : ∀ i, s.Member (v i))
    (x : ∀ i, Film (v i) σ t) (hx : ∀ i, (x i).Hot)
    (fund : Roster.Funded {p | ∀ᶠ i in l, p ∈ (x i).Record}) :
    ∃ w, ∃ c : Cast s w σ, {p | ∀ᶠ i in l, p ∈ (x i).Record} ⊆ c.film.Record := by
  apply h.compact _ fund
  intro u hu fin
  have e : ∀ᶠ i in l, ∀ p ∈ u, p ∈ (x i).Record :=
    (eventually_all_finite fin).mpr (fun _ hp => hu hp)
  obtain ⟨i,hi⟩ := e.exists
  exact ⟨v i,m i,x i,hx i,fun _ hp => hi _ hp⟩

namespace Broadcast

private lemma rank_lim {l : Ultrafilter I} {x : I → ℝ} {y : ℝ}
    (h : ∀ w c, (∀ᶠ i in l, w * x i ≤ c) → w * y ≤ c) : Tendsto x l (𝓝 y) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    by_contra! e
    have := h 1 b (by simpa)
    linarith
  · intro b hb
    by_contra! e
    have := h (-1) (-b) (by simpa)
    linarith

variable {l : Ultrafilter I} {D : I → Desk t} {v : I → Venue f}
variable {b : ∀ i, Broadcast (v i) (D i)} {d : ∀ i, Spell σ (D i)}
variable {E : Desk t} {w : Venue f} {z : Broadcast w E} {r : Spell σ E}
variable (hL : t.L ≤ L)
include hL

lemma gen_lim
    (h : {p | ∀ᶠ i in l, p ∈ ((b i).film (d i)).Record} ⊆ (z.film r).Record)
    {k} (e : PPTerm σ.V k) :
    Tendsto (fun i => rk ((d i).gen e)) l (𝓝 (rk (r.gen e))) := by
  refine rank_lim fun a c e' => (z.checkGen _ hL ..).mp (h ?_)
  exact e'.mono fun i => ((b i).checkGen _ hL ..).mpr

lemma joint_lim
    (h : {p | ∀ᶠ i in l, p ∈ ((b i).film (d i)).Record} ⊆ (z.film r).Record)
    (p) {k} (e : PPTerm σ.Local k) :
    Tendsto (fun i => rk ((d i).joint p e)) l (𝓝 (rk (r.joint p e))) := by
  refine rank_lim fun a c e' => (z.checkJoint _ hL ..).mp (h ?_)
  exact e'.mono fun i => ((b i).checkJoint _ hL ..).mpr

end Broadcast

namespace Spell

lemma pass {l : Ultrafilter ℕ} {D : ℕ → Desk t} {E : Desk t}
    (d : ∀ i, Spell σ (D i)) (r : Spell σ E) (p)
    (h : ∀ e : PPTerm σ.Local Mat.one,
      Tendsto (fun i => rk ((d i).joint p e)) l (𝓝 (rk (r.joint p e)))) :
    ∃ P : Campus.Pass (fun i => (D i).wheel p) (E.wheel p) l,
      ∀ x, P.rel (fun i => (d i).pitched p x) (r.pitched p x) := by
  refine ⟨{
    rel := fun x y => ∃ e, (fun i => (d i).joint p e) = x ∧ r.joint p e = y
    top := ⟨.top,rfl,rfl⟩
    bot := ⟨.bot,rfl,rfl⟩
    sup := by
      rintro _ _ _ _ ⟨e,rfl,rfl⟩ ⟨u,rfl,rfl⟩
      exact ⟨e.sup u,rfl,rfl⟩
    inf := by
      rintro _ _ _ _ ⟨e,rfl,rfl⟩ ⟨u,rfl,rfl⟩
      exact ⟨e.inf u,rfl,rfl⟩
    tendsto := by
      rintro _ _ ⟨e,rfl,rfl⟩
      exact h e
  }, ?_⟩
  exact fun x => ⟨.var x,rfl,rfl⟩

end Spell

/-- Variables at unary arity only. -/
inductive SoloVar (Z : Type) : Mat → Type
  | one : Z → SoloVar Z Mat.one

@[instance_reducible] def strongRoster (Z : Type) : Roster where
  V := SoloVar Z
  S := SoloVar Z
  H _ := Empty
  sv := id
  hs := Empty.elim

def strongSpell {D : Desk t} {Z} (x : Z → D.S.Single) : Spell (strongRoster Z) D where
  v
  | .one z => D.sf (x z)
  s
  | .one z => x z
  h := Empty.elim
  sv := by rintro _ ⟨⟩; rfl
  hs := by rintro _ ⟨⟩

lemma League.OnAir.terminal (h : s.OnAir) : s.campus.Terminal := by
  intro l _ K Z _ x hx
  choose v m b play using fun i => Broadcast.exists_plays (K i)
  let d (i) : Spell (strongRoster Z) (K i).toDesk := strongSpell (x i)
  obtain ⟨_,c,sub⟩ := h.gather l m (fun i => (b i).film (d i))
    (fun i => (b i).hot _)
    (by
      intro k y
      change SoloVar Z k at y
      cases y with
      | one z =>
        intro ε hε
        obtain ⟨r,p⟩ := hx z ε hε
        exact ⟨r,p.mono fun i e => play i e⟩)
  refine ⟨c.K,fun z => c.d.s (.one z),fun p => ?_⟩
  obtain ⟨P,j⟩ := Spell.pass (l := l) d c.d p (fun e => Broadcast.joint_lim h.le sub p e)
  exact ⟨P,fun i z => j (i,.one z)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
