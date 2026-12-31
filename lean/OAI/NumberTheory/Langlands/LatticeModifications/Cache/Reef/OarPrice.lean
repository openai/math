module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Oars
public import OAI.NumberTheory.Langlands.BUP.Tempo
import OAI.NumberTheory.Langlands.DelayedPrice.Delay
import OAI.NumberTheory.Langlands.UFPanel

/-!
# Packing a fleet row by uniform bounds at a detecting family of ticks

For probe diagrams it suffices to have a uniform bound per corner, by
extension of bulk and negligibility to the shape.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open DG _root_.CategoryTheory Filter BUP

set_option autoImplicit false


variable {M : Type}
variable {I : Type} {U : UFrame I} {C D : I → DGCat.{0}}
    [∀ i, Stable (C i)] [∀ i, Stable (D i)] {K : BUP U C} {L : BUP U D}

variable {J : Shape}

abbrev port {A B : DGCat.{0}} (x : Nick M A (J ⤇ B)) (j : J.Obj) :=
  x.post (vert _ j).enh

abbrev Tolled {A B : DGCat.{0}} [Stable A] [Stable B] (P : Price A.triCat)
    (Q : Price B.triCat) (c : ℝ) :=
  Row.Both (M := M) (fun f => (DMap.mk f).Toll P Q c)

variable {Pt : Type}

structure Ports (j : Pt → J.Obj) (L : BUP U D) : Prop where
  bulk (x : ∀ i, Diag J (D i)) :
    (∀ p, L.Bulk (fun i => (x i).ob (j p))) → ∀ v, L.Bulk (fun i => (x i).ob v)
  neg (x : ∀ i, Diag J (D i)) :
    (∀ p, L.Bulk (fun i => (x i).ob (j p))) →
    (∀ p, L.Neg (fun i => (x i).ob (j p))) →
    ∀ v, L.Neg (fun i => (x i).ob v)

omit [∀ i, Stable (D i)] in
theorem Ports.id : Ports (fun v : J.Obj => v) L := ⟨fun _ b => b,fun _ _ a => a⟩

variable {P : BUP.Prices C} {Q : BUP.Prices D}
    (k : K.MatchesNow P) (l : L.MatchesNow Q)
    {j : Pt → J.Obj} (wide : Ports j L)

include l

theorem Ports.corner {σ : Type} {d : σ → ℕ} :
    Ports (Probe.corner (G := ℚ) d) L :=
  ⟨fun _ => l.panel_bulk_at, fun _ => l.panel_neg_at⟩

section
variable {x y : ∀ i, (D i).Obj} (e : ∀ i, x i ≅ y i)

include e

private lemma bulk (b : L.Bulk x) : L.Bulk y := by
  let s := series U Q
  obtain ⟨⟨a,c,h⟩,k,t⟩ := l.bulk.mp b
  exact l.bulk.mpr ⟨⟨a,c,h.mono fun i ⟨u,v⟩ =>
    ⟨(s.d i).base.high_iso u (e i),(s.d i).base.low_iso v (e i)⟩⟩,
    k,t.mono fun i v => ((s.d i).mass_iso (e i)).symm.trans_le v⟩

private lemma neg (b : L.Bulk x) (a : L.Neg x) : L.Neg y := by
  apply (l.neg (bulk l e b)).mpr
  exact Tendsto.congr' (Eventually.of_forall fun i => ((series U Q).d i).mass_iso (e i)) ((l.neg b).mp a)
end

include k wide

private lemma admits (f : ∀ i, C i ⟶ (J ⤇ D i)) (h : ∀ p, ∃ c, ∀ᶠ i in U.f,
    (f i ≫ (vert _ (j p)).arr).Toll (P i) (Q i) c) :
    K.AdmitsD L J id f := by
  have admits (p) : K.Admits L id (fun i => f i ≫ (vert _ (j p)).arr) := by
    obtain ⟨_,a⟩ := h p
    exact k.admits l tendsto_id (DSeries.moves_of_toll a)
  let e p (x : ∀ i, (C i).Obj) i :
      (f i ≫ (vert _ (j p)).arr).obj (x i) ≅ ((f i).obj (x i)).ob (j p) :=
    DMap.objComp .. ≪≫ DMap.objMk _ _
  have b x (t : K.Bulk x) (p) := bulk l (e p x) ((admits p).bulk x t)
  exact ⟨fun x t => wide.bulk _ (b x t),
    fun x t a => wide.neg _ (b x t) (fun p => neg l (e p x)
      ((admits p).bulk x t) ((admits p).neg x t a))⟩

variable [BUP.Law] [U.CI]

private lemma fleet (f : ∀ i, Fleet.Ship J (C i) (D i)) (h : ∀ p, ∃ c, ∀ᶠ i in U.f,
    ((DMap.mk (f i)) ≫ (vert _ (j p)).arr).Toll (P i) (Q i) c) :
    ∃ F, Nonempty (K.Fleet L f F) := by
  have a := (admits k l wide (fun i => DMap.mk (f i)) h).via k.valid l.valid
  refine ⟨(K.sendD L J id fun i => DMap.mk (f i)).rep,Fleet.fleet_iff.mpr ?_⟩
  rwa [DMap.mk_rep]

set_option backward.isDefEq.lazyProjDelta false -- speed in the row interface
variable {w : ∀ i, Nick M (C i) (J ⤇ D i)}

theorem ship
    (h : ∀ p, ∃ c, ∀ᶠ i in U.f, Tolled (P i) (Q i) c (port (w i) (j p))) :
    ∃ a : Nick M K.cat (J ⤇ L.cat), Nonempty (Oars a w) := by
  obtain ⟨f,r⟩ := fleet k l wide (fun i => (w i).src)
    (fun p => (h p).imp fun _ a => a.mono fun _ x => x.1)
  obtain ⟨g,s⟩ := fleet k l wide (fun i => (w i).tgt)
    (fun p => (h p).imp fun _ a => a.mono fun _ x => x.2)
  obtain ⟨r⟩ := r
  obtain ⟨s⟩ := s
  choose v shift using fun m => r.transmits s k.valid (fun i => (w i).cash m)
  exact ⟨⟨f,g,v⟩,⟨r,s,fun m => (shift m).some⟩⟩

omit wide
private lemma fee {x : ∀ i, Fleet.Ship J (C i) (D i)} {X}
    (a : K.Fleet L x X) {v} {c}
    (h : ∀ᶠ i in U.f, ((DMap.mk (x i)) ≫ (vert _ v).arr).Toll (P i) (Q i) c) :
    (DMap.mk X ≫ (vert _ v).arr).Toll k.fare l.fare c :=
  ((Fleet.fleet_iff.mp ⟨a⟩).atV v).toll k l tendsto_id (DSeries.moves_of_toll h)

theorem Oars.tolled {a : Nick M K.cat (J ⤇ L.cat)} (o : Oars a w) {v c}
    (h : ∀ᶠ i in U.f, Tolled (P i) (Q i) c (port (w i) v)) :
    Tolled k.fare l.fare c (port a v) :=
  ⟨fee k l o.src (h.mono fun _ x => x.1), fee k l o.tgt (h.mono fun _ x => x.2)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
