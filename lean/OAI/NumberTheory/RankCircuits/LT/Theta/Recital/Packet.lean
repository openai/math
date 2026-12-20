module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Baton
public import OAI.NumberTheory.RankCircuits.LT.Theta.Clarina.Overlay
public import OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Refrain
public import OAI.NumberTheory.RankCircuits.LT.Amp.Ledger

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}

namespace Theta.Duet.Baton

variable {t : Duet K L} (b : t.Baton)
variable [CFT.Post]


def note : {r : Row} → (v : Spot K r) → t.Note v
  | none, v => t.clarina v (b.tc v)
  | some p, v => t.shawm v (b.radius p) (b.radius_pos p)

variable {b} in
lemma Clean.note (h : b.Clean p) (v : Spot K (some p)) :
    (b.note v).play = t.clang v :=
  t.shawm_clang _ _ _ h.radius

def line (g : GL2 (Ade K)) (x : Ade L) (v : Place K) :=
  (b.note v.spot).play (v.readG g) (t.ear v.spot x)

variable {b} in
lemma Clean.line (h : b.Clean p) (v : Spot K (some p)) (g : GL2 (Ade K))
    (hg : v.place.readG g ∈ v.ballG) (x : Ade L) :
    b.line g x v.place = if ‖t.ear v x‖ ≤ 1 then 1 else 0 := by
  rw [Baton.line,h.note,t.clang_int _ h.good _ hg,bell_def]

lemma late_line {G : Set (GL2 (Ade K))} {X : Set (Ade L)}
    (c : IsCompact G) (d : IsCompact X) :
    ∀ᶠ v in cofinite, ∀ g ∈ G, ∀ x ∈ X, b.line g x v = 1 := by
  have s := (Ade.placeG K).compact_late c
  have s' := Ade.compact_late_place d

  rw [Place.cofinite_iff,cofinite_row] at s s' ⊢
  filter_upwards [b.clean,s,s'] with p h hs hs' v g hg x hx
  rw [h.line v g (hs v g hg), ite_eq_left]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro w
  rw [ear_apply]
  exact Spot.mem_int.mp (hs' _ x hx)

lemma late (g : GL2 (Ade K)) (x : Ade L) :
    ∀ᶠ v in cofinite, b.line g x v = 1 := by
  simpa using b.late_line (isCompact_singleton (x:=g)) (isCompact_singleton (x:=x))

@[no_expose] def packet (g : GL2 (Ade K)) (x : Ade L) :=
  ∏ᶠ v, b.line g x v

lemma packet_def (g : GL2 (Ade K)) (x : Ade L) :
    b.packet g x = ∏ᶠ v, b.line g x v := by rfl

lemma cont_packet : Continuous (Function.uncurry b.packet) := by
  refine Flute.continuous_finprod
    (f:=fun (p : GL2 (Ade K) × Ade L) => b.line p.1 p.2) ?_ ?_
  · intro v
    unfold line
    exact (b.note _).continuous_play (v.continuous_readG.comp continuous_fst)
      ((t.continuous_ear _).comp continuous_snd)
  · intro p
    obtain ⟨S,c,d⟩ := exists_compact_mem_nhds p
    filter_upwards [tendsto_fst.eventually (eventually_mem_set.mpr d),
      tendsto_snd.eventually (b.late_line (c.image continuous_fst)
        (c.image continuous_snd))] with _ h e
    exact e _ ⟨_,h,rfl⟩ _ ⟨_,h,rfl⟩


@[fun_prop] lemma continuous_packet {X : Type} [TopologicalSpace X]
    {g : X → GL2 (Ade K)} {x : X → Ade L} (cg : Continuous g) (cx : Continuous x) :
    Continuous fun z => b.packet (g z) (x z) :=
  b.cont_packet.comp (cg.prodMk cx)

lemma packet_nonneg (x : Ade L) : 0 ≤ b.packet 1 x := by
  apply finprod_nonneg
  intro v
  rw [line,map_one]
  exact (b.note _).nonneg _

lemma packet_pos : 0 < b.packet 1 1 := by
  refine finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) ?_
  intro v
  rw [line,map_one,map_one]
  exact (b.note _).pos

lemma packet_diagA (a : (Ade K)ˣ) (g : GL2 (Ade K)) (x : Ade L) :
    b.packet (diagA a * g) x = b.packet g x := by
  rw [packet_def,packet_def]
  refine finprod_congr fun v => ?_
  rw [line,line,map_mul,map_diagA,Note.play_diagA]

lemma packet_upper (a : Ade K) (g : GL2 (Ade K)) (x : Ade L) :
    b.packet (upper a * g) x = Ade.ψ (a * (t.NA x * (det g)⁻¹.val)) * b.packet g x := by
  rw [packet_def,packet_def,Ade.ψ_places,← finprod_mul_distrib (Ade.late_place_ψ _) (b.late ..)]
  refine finprod_congr fun v => ?_
  rw [line,line,map_mul,map_upper,Note.play_upper,det_map,q_ear]
  rw [map_mul,map_mul v.read,div_eq_mul_inv,mul_assoc]
  rw [← Units.val_inv_eq_inv_val,← map_inv]
  rfl


variable (v : Spot K r)

@[no_expose] def rest (g : GL2 (Ade K)) (x : Ade L) :=
  ∏ᶠ w ∈ ({v.place} : Set (Place K))ᶜ, b.line g x w

lemma packet_at (g : GL2 (Ade K)) (x : Ade L) :
    b.packet g x = b.rest v g x * (b.note v).play (v.place.readG g) (t.ear v x) := by
  rw [packet_def,mul_comm,← finprod_mem_univ,
    show Set.univ = insert v.place ({v.place} : Set (Place K))ᶜ by ext; simp [em],
    finprod_mem_insert']
  · rfl
  · simp
  · exact Set.Finite.inter_of_right (b.late g x) _

lemma line_ne {g : GL2 (Ade K)} {x : Ade L} (h : b.packet g x ≠ 0)
    (w : Place K) : b.line g x w ≠ 0 := by
  rw [b.packet_at w.spot] at h
  exact right_ne_zero_of_mul h

lemma rest_congr {g g' : GL2 (Ade K)} {x x' : Ade L}
    (h : ∀ w : Place K, w ≠ v.place →
      w.readG g = w.readG g' ∧ t.ear w.spot x = t.ear w.spot x') :
    b.rest v g x = b.rest v g' x' :=
  finprod_mem_congr rfl fun w hw => by rw [line,line,(h w hw).1,(h w hw).2]

lemma packet_right (g : GL2 (Ade K)) (x : Ade L) (k : GL2 v.F) (z : t.J v) :
    b.packet (g * v.place.postG k) (t.post v z * x) =
      b.rest v g x * (b.note v).play (v.place.readG g * k) (z * t.ear v x) := by
  rw [b.packet_at v,map_mul,map_mul,Place.readG_postG,ear_post]
  congr 1
  refine b.rest_congr v fun w hw => ?_
  rw [map_mul,map_mul,Place.readG_postG_of_ne hw,t.ear_post_ne (v':=w.spot) hw,mul_one,one_mul]
  exact ⟨rfl,rfl⟩

lemma packet_tune (g : GL2 (Ade K)) (x : Ade L) (k : GL2 v.F) :
    b.packet (g * v.place.postG k) x =
      b.rest v g x * (b.note v).play (v.place.readG g * k) (t.ear v x) := by
  simpa using b.packet_right v g x k 1

lemma packet_post (g : GL2 (Ade K)) (x : Ade L) (z : t.J v) :
    b.packet g (t.post v z * x) =
      b.rest v g x * (b.note v).play (v.place.readG g) (z * t.ear v x) := by
  simpa using b.packet_right v g x 1 z

lemma χ_packet (u : (Ade L)ˣ) (hu : t.NAU u = 1) (ne : b.packet 1 u ≠ 0) :
    b.χ u = 1 := by
  refine b.small u hu (fun p w => ?_)
  have h := b.line_ne ne w.place
  rw [line,map_one] at h
  exact (t.shawm_one w _ (b.radius_pos p)).mp h


end Theta.Duet.Baton
end OAI.NumberTheory.RankCircuits.LT
