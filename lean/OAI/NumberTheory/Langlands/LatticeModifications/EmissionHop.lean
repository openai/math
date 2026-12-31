module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Tracks

/-!
# Two tiles suffice if the palette increases
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply Travel _root_.CategoryTheory

variable {I : Type} {U : UFrame I}

namespace Travel.Realm

variable {P N : Type*} [Canvas P] [Preorder P] {R : Realm U P N}

lemma Valid.hop (v : R.Valid) {x y} (a : R.Apt x) (b : R.Apt y)
    (t : x.tempo ≤ y.tempo) (p : x.pal ≤ y.pal) :
    ∃ (z : Stop U P N) (m n : N), z.pal = y.pal ∧ R.Tile x z m ∧ R.Tile z y n := by
  obtain ⟨_,hz⟩ := v.has_stop b.pal (v.mix a.in_time b.in_time t) (x.name + y.name + 1)
  obtain ⟨m,h⟩ := v.has_tile ⟨a,hz,⟨⟨le_rfl,t.2⟩,(v.tempo a.in_time).separated⟩,
    p,show x.name ≠ x.name + y.name + 1 by omega⟩
  obtain ⟨n,k⟩ := v.has_tile ⟨hz,b,⟨⟨t.1,le_rfl⟩,(v.tempo b.in_time).separated⟩,
    le_rfl,show x.name + y.name + 1 ≠ y.name by omega⟩
  exact ⟨_,m,n,by rfl,h,k⟩

end Travel.Realm

namespace Theme

variable {S : Theme I} {P : Type*} [Canvas P] [Preorder P]


lemma Farm.sub {a b : S.Farm U P} (pa : ∀ {q}, a.pal q → b.pal q)
    (ok : ∀ {d p m}, a.realm.Layout d p → (a.patch p).OK d m → (b.patch p).OK d m) :
    a.realm.Sub b.realm where
  station s := ⟨⟨pa s.pal,s.valid,s.time,fun c cm =>
    let ⟨_,pq,ps⟩ := s.small c cm; ⟨_,pa pq,ps⟩,s.top⟩, ok s.toLayout s.works⟩
  agree := id

lemma Patch.sector_sub (A : S.Patch) {g F g' F' : Face}
    (h : g' ⊆ g) (s : F ⊆ F') : (A.sector U g F).realm.Sub (A.sector U g' F').realm :=
  Farm.sub (fun q => ⟨h.trans q.1, q.2.trans s⟩) (fun _ => id)

end Theme

namespace Emission.Depot

open scoped Ac
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}

structure Lane (D : Depot K) (U : UFrame I) (x : Years K S)
    (A : S.Patch) (g F : Face) : Prop where
  valid : ((D.fleet U x).tram.see (fun _ => g)).Valid (A.sector U g F).realm

namespace Lane

variable {D : Depot K} {x : Years K S} {A : S.Patch} {g F : Face}
variable (l : D.Lane U x A g F) {i j k : S.Pad U}
include l

lemma tracks : D.Tracks x (⊤ : TempoBand U) A g F := ⟨l.valid⟩

lemma comp (a : A.Apt g F i) (b : A.Apt g F j) (c : A.Apt g F k)
    (s : i.tempo ≤ j.tempo) (t : j.tempo ≤ k.tempo) :
    D.walk x A g F i j ≫ D.walk x A g F j k = D.walk x A g F i k :=
  l.tracks.comp a b c s t

lemma along {m} (h : (A.sector U g F).realm.Tile i j m) :
    D.walk x A g F i j =
      (D.fleet U x).tram.along g i.data j.data m := by
  let T := (D.fleet U x).tram
  have : IsIso (T.enter g g j.data) := l.valid.tile_enter_iso h
  have e : T.enter g g j.data = 𝟙 _ := by
    rw [← cancel_epi (T.enter g g j.data), Category.comp_id]
    exact l.valid.enter_comp h.tgt h.tgt.active h.tgt.active h.tgt.active le_rfl le_rfl
  refine ((l.tracks.edge h).trans Tram.direct_eq).trans ?_
  change T.along g i.data j.data m ≫ T.enter g g j.data = _
  rw [e,Category.comp_id]

end Lane
end Emission.Depot
end OAI.NumberTheory.Langlands.LatticeModifications
