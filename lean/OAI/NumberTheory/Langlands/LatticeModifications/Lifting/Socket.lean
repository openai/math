module
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Dial

import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# From gates to specialized sounds

Reduction to a toll problem on generic slots (P4 despec):
* Input: Button = one neutral wire with an invertible, diffuse shift,
  plus coefficients commuting with shift and having toll one.
* Goal: tensor with some battery, finding a booth (a pair of lattices
  with energetic HN flag and the right costs on shift powers and coefficients).
* Conclusion: Trial, the input to endpoint lifting.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open ArithmeticIntersections Arith

variable {R : Arith} {X Y : R.G} {r : R.Radix} {k : ℕ}

namespace Dial

open CategoryTheory.Langlands

variable {T : R.C} {g : IsoA X X} {W : Shell X}
  (d : Dial r k W g T) (V : Shell Y)

def move {h : IsoA Y Y} (e : IsoA X Y)
    (he : g.hom ≫ₐ e.hom = e.hom ≫ₐ h.hom) :
    Dial r k (W.move e) h T where
  S := d.S
  map := by rw [Shell.map_move_left,Shell.map_move_right,d.map,he,IsoA.inv_hom_seq]
  q := d.q
  seq := d.seq
  fresh := d.fresh

theorem Sounds.move {h : IsoA Y Y} (e : IsoA X Y)
    (he : g.hom ≫ₐ e.hom = e.hom ≫ₐ h.hom)
    {f : Mor X X} {z : Mor T T} (s : d.Sounds f z) {u : Mor Y Y}
    (m : f ≫ₐ e.hom = e.hom ≫ₐ u) :
    (d.move e he).Sounds u z := by
  obtain ⟨v,hv,t⟩ := s
  refine ⟨v, ?_,t⟩
  let W' := W.move e
  let h₀ : Mor W.obj W'.obj := aid _
  have hm : W.map W' h₀ = e.hom := by rw [Shell.map_move_right,W.map_aid,Mor.aid_seq]
  let l := aid (r.v.line k) ⊗ₐ h₀
  have hl := W.map_twist W' r.v k h₀
  have sq : v ≫ₐ l = h₀ ≫ₐ v := by unfold l h₀; rw [tMap_aid,Mor.aid_seq]; exact v.seq_aid
  replace sq := congrArg (W.map (W'.twist r.v k)) sq
  rw [W.map_seq (W.twist r.v k), W.map_seq W', hl, hm, hv, m] at sq
  exact (e.hom_isIso.cancel_left.mp sq).symm

def tensor : Dial r k (W.tensor V) (g.tensor (.refl _)) (T ⊗ₒ V.obj) where
  S := d.S ▷ₐ V.obj
  map := by rw [Shell.map_tensor,d.map,V.map_aid]; rfl
  q := (tAssoc ..).inv ≫ₐ d.q ▷ₐ V.obj
  seq := by
    have hs : ShortExactA (r.bin k d.S ▷ₐ V.obj) (d.q ▷ₐ V.obj) :=
      R.exact_right V.obj d.seq
    refine hs.of_iso (.refl _) (tAssoc ..) (.refl _) ?_ ?_
    · rw [IsoA.refl_hom,Mor.aid_seq, IsoA.seq_hom_eq_iff]
      unfold Radix.bin
      change (_ - _) ▷ₐ _ = ((b r k).j _ - _ ≫ₐ (a r k).j _) ≫ₐ _
      erw [sub_tMap,Mor.sub_seq,Mor.seq_assoc (_ ⊗ₐ _), Mark.slide (b r k) W.obj V.obj,Mark.slide, wr_seq d.S]
      rfl
    · erw [IsoA.refl_hom,Mor.seq_aid,IsoA.hom_inv_seq]
  fresh := d.fresh.tensor V.obj

private theorem warm_tensor : (d.tensor V).warm = d.warm ▷ₐ V.obj := by
  change (a r k).j (W.obj ⊗ₒ V.obj) ≫ₐ
    (tAssoc _ W.obj V.obj).inv ≫ₐ _ = (_ ≫ₐ _) ▷ₐ _
  rw [← Mor.seq_assoc, Mark.slide, wr_seq]; rfl

private theorem twist_assoc :
    let J := (W.twist r.v k).tensor V
    let A := W.tensor V
    let K := A.twist r.v k
    J.map K (tAssoc ..).hom = aid _ := by
  intro J A K
  let m := a r k
  have h (Z : R.G) (B : Shell Z) :
      B.map (B.twist r.v k) (m.j B.obj) = aid _ := by
    rw [Mark.map_j,a_gen r (Nat.cast_nonneg _),tScalar_aid]
  have t : A.map J (m.j W.obj ▷ₐ V.obj) = aid _ := by
    rw [Shell.map_tensor, h, V.map_aid,tMap_aid]
  erw [← Mor.aid_seq (J.map ..),← t, ← Shell.map_seq, t, ← m.slide W.obj V.obj,
    Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  exact h _ A

theorem Sounds.tensor {f : Mor X X} {z : Mor T T} (s : d.Sounds f z) :
    (d.tensor V).Sounds (f ▷ₐ Y) (z ▷ₐ V.obj) := by
  obtain ⟨u,mu,h⟩ := s
  refine ⟨u ▷ₐ V.obj ≫ₐ (tAssoc ..).hom, ?_,?_⟩
  · erw [Shell.map_seq _ ((W.twist r.v k).tensor V), Shell.map_tensor,mu,
      V.map_aid,twist_assoc (r := r) (k := k) V,Mor.seq_aid]
  · rw [warm_tensor]
    change (_ ≫ₐ _) ≫ₐ (tAssoc ..).inv ≫ₐ _ = _
    erw [Mor.seq_assoc,IsoA.hom_inv_seq,← wr_seq, ← wr_seq,h]
    rfl

theorem poly_through {u : Fin k → Mor X X} {v : Fin k → Mor Y Y} (t : Mor X Y)
    (h : ∀ j, u j ≫ₐ t = t ≫ₐ v j) :
    poly r u ≫ₐ t = t ≫ₐ poly r v := by
  rw [poly,poly,Mor.sum_seq,Mor.seq_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Mor.seq_assoc,tScalar_nat,← Mor.seq_assoc,h,Mor.seq_assoc]

theorem poly_tensor (u : Fin k → Mor X X) (Y : R.G) :
    poly r u ▷ₐ Y = poly r (fun j => u j ▷ₐ Y) := by
  rw [poly,poly,sum_tMap]
  exact Finset.sum_congr rfl fun j _ => by rw [wr_seq,tScalar_tensor_left]

end Dial

open Walk Dial Filter

section
variable [Compatible R] {ι : Type} {m p : ℕ} {a : ℤ}

/-- Words of length at most p. -/
abbrev Dits (ι : Type) (p : ℕ) :=
  Σ n : Fin (p+1), (Fin n.val → ι)

abbrev Keys (ι : Type) (p : ℕ) := Dits ι p × Fin (boom p)

/-- Slot of positive rank, diffuse integral shift, and a finite set of
commuting-with-shift operators, costing one at the place v. -/
structure Button (r : R.Radix) (ι : Type) (p : ℕ) where
  V : R.N
  pos : 0 < len R.N V
  S : IsoA V V
  diffuse : (S.hom ▷ₐ V - V ◁ₐ S.hom).IsIso
  tooth : Keys ι p → Mor (R.nGen V) (R.nGen V)
  comm (j) : R.nGen.map S.hom ≫ₐ tooth j = tooth j ≫ₐ R.nGen.map S.hom
  toll (j) : Toll r.v (Shell.ofN V).form (Shell.ofN V).form (tooth j) 1

namespace Button

variable (q : Button r ι p)
abbrev Vg := R.nGen q.V
abbrev W := Shell.ofN q.V
abbrev g := R.nGen.iso q.S

/-- Chorus criterion for one slot. Tensor with an auxiliary bundle to reach
a stage where a booth is available that handles all its coefficients. -/
def Plays (m : ℕ) (a : ℤ) : Prop :=
  ∃ (Y Z : R.G) (V : Shell Y) (e : IsoA (q.Vg ⊗ₒ Y) Z)
    (h : IsoA Z Z) (u : Keys ι p → Mor Z Z),
    q.g.hom ▷ₐ Y ≫ₐ e.hom = e.hom ≫ₐ h.hom ∧
    (∀ j, q.tooth j ▷ₐ Y ≫ₐ e.hom = e.hom ≫ₐ u j) ∧
    ∃ c ≥ 0, c+c ≤ a*p ∧ ∃ b : Booth r ((q.W.tensor V).move e) h m p c,
      ∀ j, b.Clean (u j)

variable {q} {T : R.C} {x : ι → Mor T T}

theorem Plays.trial [Finite ι] (plays : q.Plays m a)
    (t : R.SlopeTilt) (d : Dial r (boom p) q.W q.g T)
    (cert : ∀ i : Dits ι p, d.Sounds (poly r (fun j => q.tooth (i,j))) (word x i.2))
    (pace : Pace a p) {T₀ : R.C} {x₀ : ι → Mor T₀ T₀} (amp : Amplifies x₀ x) :
    Trial t x₀ a m p := by
  obtain ⟨Y,Z,V,e,h,u,hg,hu,c,hc,a',b,hb⟩ := plays
  refine b.trial ((d.tensor V).move e (h := h) hg) t rfl _
    ?_ hc a' pace (amp.trans (.right x V.obj))
  intro n hn w
  let i : Dits ι p := ⟨⟨n,by omega⟩,w⟩
  refine ⟨fun j => u (i,j), ?_,fun _ => hb _⟩
  have ew : word (fun j => x j ▷ₐ V.obj) w = word x i.2 ▷ₐ V.obj :=
    word_map x (tRight V.obj) i.2
  rw [ew]
  refine Sounds.move _ e hg ((cert i).tensor d V) ?_
  rw [poly_tensor]
  exact poly_through _ (fun _ => hu _)

end Button

/-- Uniform gate problem. Here for each R (no uniformity across
different arithmetics needed). -/
def Tollways (r : R.Radix) (ι : Type) : Prop :=
  ∃ m a, 0 ≤ a ∧ ∀ᶠ p in atTop, ∀ q : Button r ι p, q.Plays m a

namespace Page

variable {T : R.C} {x : ι → Mor T T}
  (L : r.Sheet (boom p) T)

omit [Compatible R] in
theorem mass :
    R.deg T = boom p * len R.N L.V := by
  have h := R.deg_exact L.seq
  rw [R.deg_tensor,Shell.deg_line r.weight, Shell.rk_line] at h
  change _ = _ * (R.ofN L.V).rank
  rw [(R.ofN L.V).rank_eq_rk]
  rw [one_mul] at h
  exact (add_left_cancel h).symm

theorem trial [Finite ι]
    (t : R.SlopeTilt) (fresh : (Map.id R).IsFresh T) (hT : 0 < R.deg T)
    (f : ∀ i : Dits ι p, Radix.Letter L (word x i.2))
    (plays : ∀ q : Button r ι p, q.Plays m a)
    (pace : Pace a p) {T₀ : R.C} {x₀ : ι → Mor T₀ T₀} (amp : Amplifies x₀ x) :
    Trial t x₀ a m p := by
  rw [mass L] at hT
  let s : IsoA L.V L.V := ⟨L.S,_,L.iso.iso.hom_inv,L.iso.iso.inv_hom⟩
  have diffuse : (s.hom ▷ₐ L.V - L.V ◁ₐ s.hom).IsIso :=
    ⟨_,L.diffuse.iso.hom_inv,L.diffuse.iso.inv_hom⟩
  let q : Button r ι p := {
    V := L.V
    pos := pos_of_mul_pos_right hT (by positivity)
    S := s
    diffuse := diffuse
    tooth := fun j => coeff (f j.1) j.2
    toll := fun _ => toll ..
    comm := fun _ => comm ..
  }
  exact (plays q).trial t (dial L fresh) (fun i => sounds fresh (f i)) pace amp

end Page

end

/-- From gates to supply by binomial recut and three-way heat. -/
theorem Tollways.supply [TileAPI] [Rich R] (t : R.SlopeTilt)
    {ι : Type} [Finite ι] (h : Tollways r ι)
    {T : R.C} (tile : r.Tiled T) (hT : 0 < R.deg T)
    (x : ι → Mor T T) :
    Supply t x := by
  obtain ⟨m,a,ha,h⟩ := h
  apply supply_of_trial ha m
  filter_upwards [h,eventually_pace ha] with p hp pace
  obtain ⟨B,hB,L,l⟩ := TileAPI.letters tile (fun i : Dits ι p => word x i.2)
    (boom p) (by unfold boom; positivity)
  have ht := (TileAPI.fresh tile).tensor (R.nObj B)
  have hdeg : 0 < R.deg (T ⊗ₒ R.nObj B) := by
    have rk := R.rk_eq_zero.mpr (TileAPI.fresh tile).toIsTorsion
    have rk' : R.rk (R.nObj B) = 1 := (R.ofN B).rank_eq_rk.symm.trans hB
    rwa [R.deg_iso (tBraid ..), R.deg_tensor,rk,rk',one_mul,mul_zero,add_zero]
  refine Page.trial L t ht hdeg ?_ hp pace (Amplifies.right x (R.nObj B))
  intro i
  exact (word_map x (tRight _) i.2).symm ▸ (l i).some

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
