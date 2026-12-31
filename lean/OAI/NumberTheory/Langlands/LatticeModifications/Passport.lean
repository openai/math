module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasAction
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Across
public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetImprint
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect

/-! # Finite precision equivariance of residue pages -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {l : ℕ∞}

open Lat in
lemma Lat.SameJet.shrinkBy' {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
    {L : Lat p n R} {g g'} (h : L.SameJet l g g') (i : ℤ) :
    (shrinkBy i L).SameJet l g g' := by
  constructor
  · rw [(shrinkHom_gauge _).shrink,(shrinkHom_gauge _).shrink,h.tgt]
  · intro m hm x hx
    obtain ⟨x,hxx,rfl⟩ := (mem_transport ..).mp hx
    rw [scale_apply,map_smul,map_smul,← smul_sub,← scale_apply,
      (shrinkHom_gauge _).shrink,← shrinkBy_add, add_comm, shrinkBy_add]
    exact (mem_transport ..).mpr ⟨_,h.sub _ hm _ hxx,rfl⟩

namespace uAtlas
open isoJet

variable [Finite E] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {σ : E ≃ E} {w : List (Step n E)} {m : ℕ∞}
    {X : Space k} {G : GD X} {s : GhostSystem p G n}
    {R : CommAlgCat.{0} k} [PerfectRing R p]
    (h : Room w l m)

instance [PerfectLocal p (uAtlas p k σ w l)] :
    PerfectLocal p (action p k σ h).gd.arr := by
  change PerfectLocal _ (pb (isoJet.src p k n E m) (returnLeg.base ..))
  infer_instance

variable (p k σ) in
def passportDry : (action p k σ h).gd.arr ⟶ isoJet p k n E m :=
  pb.fst .. ≫ isoJet.F p k n m 1 σ

/-- A vertex lattice up to scaling. -/
def VertexSeat (f : uAtlas p k σ w l ⟶ X) (i : E) (L : s.Lat) : Prop :=
  ∃ (j : ℕ) (t : ℤ), ∀ {R : CommAlgCat.{0} k} [PerfectRing R p]
    (x : uAtlas p k σ w l R), L.atPt (f.app x) =
      shrinkBy t (lat.lattice (x.path.v j i))

variable {f : uAtlas p k σ w l ⟶ X} {L M : s.Lat} {i : E}
    {x y : uAtlas p k σ w l R} {a : (action p k σ h).gd.arr R} {g g' : Gauge n E (Ghost p R)}

lemma VertexSeat.moveGauge (hL : VertexSeat f i L) (e : (action p k σ h).gd.Edge a x y)
    (r : Imprint ((passportDry p k σ h).app a) g) :
    (L.atPt (f.app x)).gauge (g i) = L.atPt (f.app y) := by
  obtain ⟨rfl,rfl⟩ := e
  obtain ⟨j,t,eq⟩ := hL
  rw [eq,eq,(Lat.shrinkHom_gauge _).shrink]
  congr 1
  change _ = lat.lattice ((move h _ _ a.2).path.v j i)
  erw [path_move,transport_v]
  exact r.carries _ (live h _ _ a.2 j) _

lemma VertexSeat.same (hL : VertexSeat f i L) (e : (action p k σ h).gd.Edge a x y)
    (r : Imprint ((passportDry p k σ h).app a) g)
    (r' : Imprint ((passportDry p k σ h).app a) g') :
    (L.atPt (f.app x)).SameJet l (g i) (g' i) := by
  obtain ⟨rfl,rfl⟩ := e
  obtain ⟨j,t,eq⟩ := hL
  rw [eq]
  exact (r.agree r' (canShift_v (src_link _ _ a.2) h j) i).shrinkBy' t
open GhostSystem.Lat in
def vertexPassport (hu : 0 < m)
    (hL : VertexSeat f i L) (hM : VertexSeat f i M)
    {d : ℕ} (hd : d ≤ l) (hp : L.shrink d ≤ M) :
    Passport L M f (action p k σ h).gd where
  rep a g := ∃ G, Imprint ((passportDry p k σ h).app a) G ∧ g = G i
  cover a := by
    obtain ⟨G,r⟩ := imprint hu ((passportDry p k σ h).app a)
    exact ⟨_, G,r,rfl⟩
  map φ := by
    rintro a g ⟨G,r,rfl⟩
    rw [Hom.naturality]
    exact ⟨_,r.map φ,rfl⟩
  comp {R} _ {a b} e := by
    rintro g g' ⟨G,r,rfl⟩ ⟨G',r',rfl⟩
    refine ⟨G'*G, ?_,rfl⟩
    have lnk : (tgt ..).app a.val.1 = (src ..).app b.val.1 := (action p k σ h).link a b e
    have lk : (tgt ..).app ((F p k n m 1 σ).app a.val.1) =
        (src ..).app ((F p k n m 1 σ).app b.val.1) := by
      erw [← Space.comp_app, ← Space.comp_app _ (src ..), F_tgt, F_src, Space.comp_app, lnk]; rfl
    change Imprint ((F p k n m 1 σ).app (follow _ _ lnk)) _
    rw [F_follow _ _ _ _ _ lk]
    exact r.follow r' _
  top he := by
    rintro ⟨G,r,rfl⟩
    exact hL.moveGauge h he r
  bot he := by
    rintro ⟨G,r,rfl⟩
    exact hM.moveGauge h he r
  agree he := by
    rintro ⟨G,r,rfl⟩ ⟨G',r',rfl⟩ v hv
    apply hp _
    change _ ∈ (shrinkBy _ (L.atPt _)).sub
    rw [← hL.moveGauge h he r]
    exact (hL.same h he r r').sub _ hd _ hv

end uAtlas
end OAI.NumberTheory.Langlands.LatticeModifications
