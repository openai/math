/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Equal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo

open Arena HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj}

variable {P : Board G}

/-- Map carrying a body onto another, matching runs through board precision. -/
structure Bridge (a : Body P X) (b : Body P Y) (u : X ⟶ₕ Y) : Prop where
  epi : u.Surjective
  cut (k t) : u.image ((a.run k).cut t) ≡ₐ[P.g] (b.run k).cut t

namespace Bridge
variable {a : Body P X} {b : Body P Y} {c : Body P Z}
variable {u : X ⟶ₕ Y} {v : Y ⟶ₕ Z}

lemma comp (g : Bridge b c v) (h : Bridge a b u) : Bridge a c (v.comp u) :=
  ⟨g.epi.comp h.epi, fun k t => by
    rw [Hom.image_comp]
    exact (ee_image _ (h.cut k t)).trans (g.cut k t)⟩

variable (h : Bridge a b u)

lemma push_match (k) : Match P.g (h.epi.push (a.run k)) (b.run k) := h.cut k

lemma near (k) : (h.epi.push (a.run k)).nd (b.run k) ≺ₐ[P.prec] 1 :=
  P.near b.size (h.push_match k) (push_fits _ (a.fit k)) (b.fit k)

lemma tiny (k) : (h.epi.push (a.run k)).nd (b.run k) ≺ 1 := by trop [h.near k]

lemma gentle : Gentle h.epi.cutMap :=
  push_gentle _ (by trop [a.size,b.size,a.volume,b.volume])

include h

lemma energy (k) : b.energy k ≤ₐ[P.prec] a.energy k := by
  apply b.fluid.le a.fluid
  intro i j t s
  exact (P.leak_le (h.cut i t).2 (h.cut j s).1).trans (.of_le (u.leak_image_le _ _))

lemma ui (i j) (m : (a.run i).unitPt.UI (a.run j).unitPt) :
    (b.run i).unitPt.UI (b.run j).unitPt :=
  ((Pt.UI.of_tiny (h.tiny i)).symm.trans (h.gentle.ui m)).trans (.of_tiny (h.tiny j))

private lemma push_plane (ha : a.Ready) :
    ∃ B, b.Plays B ∧ ∀ f A, (a.car ha).Seen f A →
      (B.render f).Seen (h.epi.push A).unitPt := by
  obtain ⟨F,k⟩ := h.gentle.carry a.tangent_zero (b.tangent_zero.of_tiny (h.tiny _))
  have p (i) : (F ((a.plane ha).base (P.dir i))).Seen (b.run i).unitPt := by
    apply (k.seen (a.plays ha i)).of_tiny
    rw [Pt.d_comm]
    exact h.tiny i
  have z (v) : tr (F ((a.plane ha).base v)) = 0 := by
    obtain ⟨i,rfl⟩ := P.onto v
    have t := (p i).tr
    change HasSt ((b.run i).ntr - b.base.ntr) _ at t
    rw [Flag.ntr_eq,b.tr_run i,Flag.ntr_eq,sub_self] at t
    exact t.unique HasSt.zero
  obtain ⟨B,base,render⟩ := (k.lax _).shadow _ z
  exact ⟨B,fun i => by rw [base]; exact p i,
    fun _ _ s => by rw [render s.pl]; exact k.seen s.seen⟩

lemma ready (ha : a.Ready) : b.Ready :=
  let ⟨B,p,_⟩ := h.push_plane ha
  ⟨B,p⟩

lemma seen {ha : a.Ready} {f A} (r : (a.car ha).Seen f A) :
    (b.car (h.ready ha)).Seen f (h.epi.push A) := by
  obtain ⟨B,p,m⟩ := h.push_plane ha
  rw [← b.plane_eq (h.ready ha) p] at m
  exact ⟨r.pl,m _ _ r⟩

lemma gain {ha : a.Ready} {f A} (r : (a.car ha).Seen f A) (fit : A.Fits P.g) :
    P.Gain (fun t => (u.image (A.cut t)).dim - (u.image (a.base.cut t)).dim) (b.price f) := by
  have s := b.gain (h.ready ha) (h.seen r) (h.seen (a.base_seen ha))
    (push_fits h.epi fit) (push_fits h.epi (a.fit _))
  simpa only [Hom.Surjective.cut_push] using s

lemma price_le (ha : a.Ready) {f} (p : PL f) (n : 0 ≤ f) : b.price f ≤ a.price f := by
  obtain ⟨A,r,t,fit,_⟩ := a.witness_nn ha p n
  apply (h.gain r fit).le (a.gain ha r (a.base_seen ha) fit (a.fit _))
  intro s
  apply AlmostLE.of_le
  have l := u.leak_image_le (A.cut s) (a.base.cut s)
  rwa [Sub.leak,inf_of_le_right (u.image_mono (t s)),Sub.leak,inf_of_le_right (t s)] at l
