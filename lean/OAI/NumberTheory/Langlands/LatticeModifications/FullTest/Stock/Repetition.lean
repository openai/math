module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.LooseSlot
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Sum
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Assemble
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-!
# Positive identification for repeated packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open DG Cube Filter

open SlotL Limits Topology

variable {g : I → Grade}
variable {p q : S.PacketL} {x y z : Batch M.N}

def Repetition {S : Stock M} (g : I → Grade) (x : Batch M.N) (p : S.PacketL) :=
  ∃ y : Batch M.N, p.val.box = x.mul y ∧ ∀ᶠ i in S.U.f, ∀ j, ((y i).term j).g = g i

namespace Repetition

private abbrev Uniform (S : Stock M) (g : I → Grade) (y : Batch M.N) :=
  ∀ᶠ i in S.U.f, ∀ j, ((y i).term j).g = g i

private lemma carried (e : p.val.box = x.mul y) (d : rkL p ≠ 0)
    (u : Uniform S g y) (v : Uniform S g z) :
    Carried S.s p.val ⟨x.mul z,p.val.tag⟩ := by
  refine ⟨rfl,?_⟩
  have h := occupied d
  rw [e] at h ⊢
  filter_upwards [h,u,v] with i h u v
  obtain ⟨_,k⟩ := h.some
  rintro ⟨j,l⟩
  exact ⟨(j,k),congrArg (((x i).term j).g + ·) ((v l).trans (u k).symm)⟩

private lemma split (b : S.E.Basic) (t : Entry I Idle)
    (h : S.OKL ⟨x.mul y,t⟩) (k : S.OKL ⟨x.mul z,t⟩)
    (l : S.OKL ⟨x.mul (y.plus z),t⟩) :
    Added (S := S) ⟨_,h⟩ ⟨_,k⟩ ⟨_,l⟩ := by
  have go {c d : Batch M.N} (h : S.OKL ⟨x.mul c,t⟩) (k : S.OKL ⟨x.mul d,t⟩)
      (f : MX M c d) (s : Upper.Sealed S.E S.w.region f) :
      S.bookL.Go false (⟨_,h⟩ : S.PacketL).val (⟨_,k⟩ : S.PacketL).val (f.wl x) :=
    goHere (p := ⟨_,h⟩) (q := ⟨_,k⟩) le_rfl (s.uses.wl x)
  have inl := go h l (fun i _ => Mat.inl _ _ (y i) (z i))
    (b.good.mono fun _ j _ => Upper.Seal.rows j (fun _ => .id j))
  have inr := go k l (fun i _ => Mat.inr _ _ (y i) (z i))
    (b.good.mono fun _ j _ => Upper.Seal.rows j (fun _ => .id j))
  have fst := go l h (fun i _ => Mat.fst _ _ (y i) (z i))
    (b.good.mono fun _ j _ => Upper.Seal.cols j (fun _ => .id j))
  have snd := go l k (fun i _ => Mat.snd _ _ (y i) (z i))
    (b.good.mono fun _ j _ => Upper.Seal.cols j (fun _ => .id j))
  refine ⟨S.bookL.arrow _ _ _,S.bookL.arrow _ _ _,S.bookL.arrow _ _ _,S.bookL.arrow _ _ _,
    (S.bookL.arrow_comp inl fst).trans ?_,
    (congrArg₂ _ (S.bookL.arrow_comp fst inl) (S.bookL.arrow_comp snd inr)).trans ?_⟩
  · refine congrArg (S.bookL.arrow _ _) (Eq.trans ?_ (MX.wl_id (M := M) y x))
    erw [← MX.wl_seq]
    exact congrArg _ (MX.ext fun _ _ => Mat.inl_fst ..)
  · rw [← map_add]
    refine congrArg (S.bookL.arrow _ _) (Eq.trans ?_ (MX.wl_id (M := M) (y.plus z) x))
    erw [← MX.wl_seq,← MX.wl_seq,← MX.wl_add]
    exact congrArg _ (MX.ext fun _ _ => Mat.plus_total ..)

private lemma shiftIso
    (e : p.val.box = x.mul y) (d : q.val.box = x.mul z)
    (t : p.val.tag.width = q.val.tag.width)
    (h : ∀ᶠ i in S.U.f, ∃ f : Upper.YMat M i (y i) (z i), ∃ g,
      Upper.Seals S.E.guard S.w.region i f g) : Nonempty (p ≅ q) := by
  choose! f g k using (fun i (h : ∃ f : Upper.YMat M i (y i) (z i), ∃ g,
    Upper.Seals S.E.guard S.w.region i f g) => h)
  have h := h.mono k
  have u : Upper.Sealed S.E S.w.region (p := y) (q := z)
      (fun i _ => f i) := h.mono fun _ z _ => z.forth
  have v : Upper.Sealed S.E S.w.region (p := z) (q := y)
      (fun i _ => g i) := h.mono fun _ z _ => z.fro
  rcases p with ⟨⟨_,_⟩,_⟩
  rcases q with ⟨⟨_,_⟩,_⟩
  dsimp only at e d
  subst_vars
  refine ⟨Program.arrowIso (goHere t.le (u.uses.wl x)) (goHere t.ge (v.uses.wl x)) ?_ ?_⟩
  · dsimp only
    erw [← MX.wl_seq,← MX.wl_id]
    exact MX.Same.wl (h.mono fun _ z _ => z.to_fro) x
  · dsimp only
    erw [← MX.wl_seq,← MX.wl_id]
    exact MX.Same.wl (h.mono fun _ z _ => z.fro_to) x

variable (b : S.E.Basic) (a : S.Ideal)

private lemma single (g : I → Grade) {f : I → ℝ} (n : ∀ i, 0 ≤ f i) :
    ∃ z : Batch M.N, Uniform S g z ∧ weight M z = f ∧
      (S.E.Basic → ∀ y, Uniform S g y → weight M y = f →
       ∀ᶠ i in S.U.f, ∃ l : Upper.YMat M i (y i) (z i), ∃ r,
         Upper.Seals S.E.guard S.w.region i l r) := by
  choose X w using fun i => (M.bench i).has_rank _ (n i)
  refine ⟨fun i => Pkt.atom (g i) (X i), Eventually.of_forall (fun _ _ => rfl),?_,?_⟩
  · funext i
    change (∑ _ : Unit, (M.bench i).rank (X i)) = _
    rw [Fintype.sum_unique,w]
  · intro b y u m
    filter_upwards [u,b.guard,b.bank] with i d c k
    exact Upper.seals_single c.2 k _ d ((w i).trans (congrFun m.symm i))

include b a

private lemma pad
    (e : p.val.box = x.mul y) (u : Uniform S g y) (d : rkL p ≠ 0)
    (f : I → ℝ) (l : weight M y ≤ f)
    (t : Tendsto (weight M x * f) S.U.f (𝓝 (rkL p))) :
    ∃ p' y', Padded p p' ∧ p'.val.box = x.mul y' ∧ Uniform S g y' ∧ weight M y' = f := by
  obtain ⟨z,v,w,_⟩ := single (S := S) g (f := f - weight M y)
    (fun i => sub_nonneg.mpr (l i))
  have r : Uniform S g (y.plus z) := by
    filter_upwards [u,v] with i u v
    rintro (j|j)
    · exact u j
    · exact v j
  have h : weight M (y.plus z) = f := by
    rw [show weight M (y.plus z) = weight M y + weight M z
          from funext (Upper.weight_plus _ _ _), w, add_sub_cancel]
  have mul (j) : weight M (x.mul j) = weight M x * weight M j :=
    funext (weight_mul _ _ _)
  have s : Tendsto (weight M (x.mul z)) S.U.f (𝓝 0) := by
    rw [mul,w,mul_sub,← mul,← e,← sub_self (rkL p)]
    exact t.sub (boundL p).tends
  rw [← h,← mul] at t
  have i := carried e d u v
  have j := carried e d u r
  have k := i.ok a (boundL p) s
  have m := j.ok a (boundL p) t
  refine ⟨⟨_,m⟩,_, ⟨j, ⟨_,k⟩,i, tendsto_nhds_unique (boundL ⟨_,k⟩).tends s,?_⟩, rfl,r,h⟩
  rcases p with ⟨⟨_,_⟩,_⟩
  dsimp only at e; subst_vars
  exact split b _ _ k m

/-- Tensor a fixed batch on the right by any pure-grade family, with no size/rank bound
before tensoring. At fixed width and limiting rank, any two such legal packets for a
common grade are identified by a positive arrow. -/
theorem identified [Serre.Available.{0}] [FoilLaw] (c : S.Torch)
    (h : Repetition g x p) (k : Repetition g x q)
    (u : p.val.tag.width = q.val.tag.width) (w : rkL p = rkL q) :
    ∃ l : p ⟶ q, S.PositiveL (Taut.beam l) := by
  obtain ⟨y,e,v⟩ := h
  obtain ⟨z,j,r⟩ := k
  refine identified_padding c w (fun d => ?_)
  let f := fun i => max (weight M y i) (weight M z i)
  have t : Tendsto (weight M x * f) S.U.f (𝓝 (max (rkL p) (rkL q))) := by
    have : weight M x * f = fun i => max (wtL p i) (wtL q i) := by
      funext i
      unfold wtL
      rw [e,j,weight_mul,weight_mul]
      exact mul_max_of_nonneg _ _ (weight_nonneg ..)
    rw [this]
    exact (boundL p).tends.max (boundL q).tends
  rw [w,max_self] at t
  obtain ⟨q',_,k,j',r',m⟩ := pad b a j r (w ▸ d) f (fun _ => le_max_right ..) t
  rw [← w] at t
  obtain ⟨p',_,h,e',v',l⟩ := pad b a e v d f (fun _ => le_max_left ..) t
  obtain ⟨o,V,T,G⟩ := single (S := S) g (f := f)
    (fun _ => le_sup_of_le_left (weight_nonneg ..))
  rw [← T,← show weight M (x.mul o) = weight M x * weight M o
        from funext (weight_mul _ _ _)] at t
  let O : S.PacketL := ⟨_,(carried e d v V).ok a (boundL p) t⟩
  obtain ⟨i⟩ := shiftIso (q := O) e' rfl (congrArg _ h.1.tag) (G b _ v' l)
  obtain ⟨i'⟩ := shiftIso (q := O) j' rfl
    ((congrArg Entry.width k.1.tag).trans u.symm) (G b _ r' m)
  exact ⟨_,_,h,k,⟨i ≪≫ i'.symm⟩⟩

end Repetition

variable [Serre.Available.{0}]

theorem repetition_identified [FoilLaw] (b : S.E.Basic) (a : S.Ideal) (c : S.Torch)
    {p q : S.Packet}
    (h : Repetition g x (S.inclusion.f.obj p)) (k : Repetition g x (S.inclusion.f.obj q))
    (u : p.val.tag.width = q.val.tag.width) (w : S.test.rank p = S.test.rank q) :
    ∃ f : p ⟶ q, S.Positive (Taut.beam f) := by
  obtain ⟨y,e⟩ := Repetition.identified b a c h k u w
  obtain ⟨f,rfl⟩ := S.inclusion.f.map_surjective y
  refine ⟨f,(positive_via c).mpr ?_⟩
  intro _ _ _ v k _ _ _
  exact Taut.acyclic _ (PositiveL.rod e c.bright v (k ⊥) (k ⊤))

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
