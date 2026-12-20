module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Hook
public import OAI.NumberTheory.RankCircuits.XL.Seed.Pick

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function North NumberField Filter Topology

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {a : Gal.Anchor p} {S T : Finset Nat.Primes}

namespace Dispatcher
variable (d : Dispatcher a S K)

local notation "k" => ZMod p

lemma spin (g) : a.bar.adj g = slAdj p (d.L.R (d.send g)) :=
  congrArg (slAdj p) (Units.ext (d.bar g).symm)

open Spy

structure Panel (a : Gal.Anchor p) (S T : Finset Nat.Primes) where
  c : GQ → sl p
  b : S → sl p
  framed : a.bar.Framed S T c b

namespace Panel
variable (w : Panel a S T)

lemma mul (g h) : w.c (g*h) = w.c g + a.bar.adj g (w.c h) :=
  w.framed.1.2 g h

lemma one : w.c 1 = 0 := by
  have e := w.mul 1 1
  rw [map_one,Module.End.one_apply,one_mul] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

def shape (q : S) (g) := a.bar.adj g (w.b q) - w.c g

lemma init (q) : w.shape q 1 = w.b q := by
  rw [shape,map_one,Module.End.one_apply,one,sub_zero]

def goal (x : sl p) (q : S) (g) := flash (w.shape q g) x

lemma move (x q g t) :
    w.goal (d.L.beat (d.send t) x) q (t*g) = (cycl₁ p t).val * w.goal x q g -
      flash (w.c t) (d.L.beat (d.send t) x) := by
  have e : w.shape q (t*g) = a.bar.adj t (w.shape q g) - w.c t := by
    rw [shape,map_mul,Module.End.mul_apply,mul,shape,map_sub]; abel
  rw [goal,e,d.spin,map_sub,AddMonoidHom.sub_apply,d.L.flash_map,d.det]
  rfl

def hook (x : sl p) : d.Hook T (w.goal x) where
  χ t := flash (w.c t) x
  start q g t m := by
    have e := w.move d x q g t
    rwa [(d.ker _).mpr m,Dance.one,d.den_cycl m,Units.val_one,one_mul] at e
  finish q g h := by
    have e : w.shape q (g * loc q.val h) = w.shape q g := by
      rw [shape,mul,w.framed.2.2 q h,map_mul,Module.End.mul_apply,map_sub,shape]; abel
    rw [goal,e]; rfl
  quiet := by
    have e : ∀ᶠ t in 𝓝 1, w.c t = 0 :=
      w.framed.1.1.continuousAt ((isOpen_discrete {0}).mem_nhds w.one)
    exact e.mono fun t h ↦ by rw [h,map_zero]; rfl
  usual q m h n g := by
    have ms : q ∉ S := fun e ↦ m (Finset.mem_union_left _ e)
    rw [mul_assoc,mul,mul (g := loc q h),w.framed.2.1 q m h n,d.spin (loc q h),
      d.unram ms h n,map_one,map_one,Module.End.one_apply,zero_add,← mul,inv_mul_cancel,
      one,map_zero]
    rfl

variable {s : Salvo K S p}

lemma draw (u : Tuning s) :
    ∃ f : d.L.sil (s.twirl T), ∀ x, d.Match u (w.goal x) (f.val x) := by
  choose f h using fun x ↦ (w.hook d x).realize u
  refine ⟨⟨.ofMapSub f ?_,?_⟩,h⟩
  · intro x y
    have e : w.goal (x-y) = w.goal x - w.goal y := by
      funext q g
      rw [goal,map_sub]; rfl
    exact (h _).unique (by rw [e]; exact (h x).sub (h y))
  · refine Dance.duet_still.mpr (fun g x ↦ ?_)
    obtain ⟨t,rfl⟩ := d.onto g
    exact (h _).unique ((h x).move t _ (fun q g ↦ w.move d x q g t))

lemma readback (w' : Panel a S T) (u : Tuning s)
    (h : ∀ x, ∃ m : s.Circle T, d.Match u (w.goal x) m ∧ d.Match u (w'.goal x) m)
    (e : w.b d.station = w'.b d.station) :
    w.c = w'.c ∧ w.b = w'.b := by
  have goal_eq (x) : w.goal x = w'.goal x := by
    obtain ⟨m,y,z⟩ := h x
    exact y.inject z (by rw [goal,goal,init,init,e])
  have eq (q g) : w.shape q g = w'.shape q g :=
    d.L.flash_inj (DFunLike.ext _ _ fun x ↦ congrFun (congrFun (goal_eq x) q) g)
  refine ⟨funext fun g ↦ ?_,funext fun q ↦ by rw [← init,← init,eq]⟩
  have v := eq d.station g
  rw [shape,shape,e] at v
  exact sub_right_inj.mp v

end Panel

lemma encode (s : Salvo K S p) (dis : Disjoint T S)
    (t : Finset ((GQ → sl p) × (S → sl p)))
    (framed : ∀ z ∈ t, a.bar.Framed S T z.1 z.2) :
    t.card ≤ Nat.card (d.L.sil (s.twirl T)) * Nat.card (sl p) := by
  obtain ⟨u⟩ := tuning s
  let w (z : t) : Panel a S T := ⟨_,_,framed z.val z.prop⟩
  choose f h using fun z ↦ (w z).draw d u
  have := d.L.sil_finite s dis
  rw [← Nat.card_prod,← Fintype.card_coe,← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun z ↦ (f z,(w z).b d.station)) ?_
  intro z y e
  obtain ⟨c,b⟩ := (w z).readback d (w y) u (fun x ↦
    ⟨_,h z x,by rw [show f z = f y from congrArg Prod.fst e]; exact h y x⟩)
      (congrArg Prod.snd e)
  exact Subtype.ext (Prod.ext c b)
